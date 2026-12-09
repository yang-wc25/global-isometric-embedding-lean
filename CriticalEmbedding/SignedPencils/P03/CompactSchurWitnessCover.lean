import CriticalEmbedding.SignedPencils.P03.JointSchurIncidenceDifferential

/-! # Projection of the normalized Schur witness family

At a fixed frame and direction tuple, each true witness has its own
regular-level chart. Compactness of the product of unit spheres gives
one open neighborhood of the underlying frame and directions on which
every possible witness is covered. No choice of a continuous witness
as the directions move is required.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Metric SignedPencilScratch
open scoped ContDiff Matrix.Norms.Elementwise

section Projection

variable {X V Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology (X × V)]
  [TopologicalSpace Y] [T1Space Y] [Zero Y]

/-- Project every nearby zero with a witness in the given compact family.
The chart bound applies separately to each actual zero above the center. -/
theorem compact_witness_projected_charts
    (x₀ : X) (K : Set V) (hK : IsCompact K)
    (O : Set (X × V)) (hO : IsOpen O) (hcent : ∀ v ∈ K, (x₀,v) ∈ O)
    (f : X × V → Y) (hf : ContinuousOn f O) (cost budget : ℕ)
    (hc : ∀ v ∈ K, f (x₀,v) = 0 →
      ∃ (N : Set (X × V)) (m : ℕ) (U : Set (Fin m → ℝ)) (γ : (Fin m → ℝ) → X × V),
        IsOpen N ∧ (x₀,v) ∈ N ∧ IsOpen U ∧ ContDiffOn ℝ ∞ γ U ∧
        m+cost ≤ budget ∧ N ∩ f ⁻¹' {0} ⊆ γ '' U) :
    ∃ (A : Set X) (I : Set {v : V // v ∈ K ∧ f (x₀,v) = 0}) (m : I → ℕ)
      (U : ∀ i, Set (Fin (m i) → ℝ)) (g : ∀ i, (Fin (m i) → ℝ) → X),
      IsOpen A ∧ x₀ ∈ A ∧ I.Countable ∧
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (g i) (U i) ∧ m i + cost ≤ budget) ∧
      ∀ x ∈ A, (∃ v ∈ K, f (x,v) = 0) → x ∈ ⋃ i, g i '' U i := by
  classical
  let B := {v : V // v ∈ K ∧ f (x₀,v) = 0}
  choose N m U γ hN hcenter hU hγ hdim hcover using
    fun v : B => hc v v.property.1 v.property.2
  obtain ⟨I,hI,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable N hN
  let D := O ∩ f ⁻¹' ({0}ᶜ : Set Y)
  have hD : IsOpen D := hf.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl
  have hc' : ({x₀} : Set X) ×ˢ K ⊆ D ∪ ⋃ i, N i := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have he : x = x₀ := hx
    subst x
    by_cases hz : f (x₀,v) = 0
    · exact Or.inr (mem_iUnion.mpr ⟨⟨v,hv,hz⟩,hcenter ⟨v,hv,hz⟩⟩)
    · exact Or.inl ⟨hcent v hv,hz⟩
  obtain ⟨A,W,hA,_,hxA,hKW,hAW⟩ := generalized_tube_lemma isCompact_singleton hK
    (hD.union (isOpen_iUnion hN)) hc'
  refine ⟨A,I,fun i => m i.val,fun i => U i.val,fun i => Prod.fst ∘ γ i.val,
    hA,hxA (mem_singleton _),hI,?_,?_⟩
  · intro i
    exact ⟨hU i.val,(hγ i.val).fst,hdim i.val⟩
  · intro x hx
    rintro ⟨v,hv,hz⟩
    have h := hAW (show (x,v) ∈ A ×ˢ W from ⟨hx,hKW hv⟩)
    have hN' : (x,v) ∈ ⋃ i, N i := h.resolve_left (fun hd => hd.2 hz)
    rw [← hunion] at hN'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hN'
    obtain ⟨hiI,hin⟩ := mem_iUnion.mp hi
    obtain ⟨z,hzU,hez⟩ := hcover i ⟨hin,hz⟩
    exact mem_iUnion.mpr ⟨⟨i,hiI⟩,z,hzU,congrArg Prod.fst hez⟩

end Projection

/-- Each slot has a nonzero scalar ambiguity. Unit norm removes this
ambiguity without shrinking the set of projected failed directions. -/
def normalizedSchurWitnesses (G r : ℕ) : Set (SchurNormalArray G r) :=
  Set.pi univ (fun _ => sphere (0 : Matrix (Fin r) (Fin r) ℝ) 1)

theorem normalizedSchurWitnesses_compact (G r : ℕ) : IsCompact (normalizedSchurWitnesses G r) :=
  isCompact_univ_pi fun _ => isCompact_sphere _ _

theorem normalizedSchurWitnesses_ne_zero {G r : ℕ} {Λ : SchurNormalArray G r}
    (h : Λ ∈ normalizedSchurWitnesses G r) (i : Fin G) : Λ i ≠ 0 := by
  have hv := h i (mem_univ i)
  change dist (Λ i) 0 = 1 at hv
  rw [dist_zero_right] at hv
  exact norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)

theorem normalizeSchurWitnesses_mem {G r : ℕ} (Λ : SchurNormalArray G r) (h : ∀ i, Λ i ≠ 0) :
    (fun i => ‖Λ i‖⁻¹ • Λ i) ∈ normalizedSchurWitnesses G r := by
  intro i _
  change dist (‖Λ i‖⁻¹ • Λ i) 0 = 1
  rw [dist_zero_right,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (Λ i))),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h i))]

section Material

variable {X K E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] [AddCommGroup E] [Module ℝ E]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance compactSchurCoverWAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- Evaluation of the material pencil at a frame of held forms. -/
def framedSchurForm (T : K →ₗ[ℝ] W) (u : X) : K →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  (W.subtype.flip u).comp T

/-- The actual restricted differential, valued in bilinear forms on both
kernels and independent of the bases used for a local Schur chart. -/
def framedSchurNormal (P : Submodule ℝ X) (T : K →ₗ[ℝ] W) (v : X) :
    P →ₗ[ℝ] (framedSchurForm W T v).ker →ₗ[ℝ] (framedSchurForm W T v).flip.ker →ₗ[ℝ] ℝ where
  toFun p := ((framedSchurForm W T (p : X)).flip.domRestrict
    (framedSchurForm W T v).flip.ker).flip.domRestrict (framedSchurForm W T v).ker
  map_add' p q := by
    ext a b
    change (T a : LinearMap.BilinForm ℝ X) ((p : X) + (q : X)) b = _
    rw [map_add]
    rfl
  map_smul' c p := by
    ext a b
    change (T a : LinearMap.BilinForm ℝ X) (c • (p : X)) b = _
    rw [map_smul]
    rfl

private def rectangularBasisReadings {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {r : ℕ} (L : Basis (Fin r) ℝ A) (R : Basis (Fin r) ℝ B) :
    (A →ₗ[ℝ] B →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  (L.constr ℝ).symm.trans (LinearEquiv.piCongrRight fun _ => (R.constr ℝ).symm)

/-- The matrix witness is obtained from failure of the same frame's
intrinsic restricted derivative, in any designated pair of bases. -/
theorem framedSchurFailure_equation {r : ℕ} (P : Submodule ℝ X) (T : K →ₗ[ℝ] W) (v : X)
    (L : Basis (Fin r) ℝ (framedSchurForm W T v).ker)
    (R : Basis (Fin r) ℝ (framedSchurForm W T v).flip.ker)
    (hsym : ∀ q : W, ∀ w y : X, (q : LinearMap.BilinForm ℝ X) w y = (q : LinearMap.BilinForm ℝ X) y w)
    (hbad : ¬ Function.Surjective (framedSchurNormal W P T v)) :
    ∃ Λ : Matrix (Fin r) (Fin r) ℝ, Λ ≠ 0 ∧ ∀ p : P,
      ∑ a, ∑ t, Λ a t * (T (L a) : LinearMap.BilinForm ℝ X) p (R t) = 0 := by
  let e := rectangularBasisReadings L R
  let N := framedSchurNormal W P T v
  let S := restrictedCubicSchur W P (fun a => T (L a)) (fun t => (R t : X))
  have he (p : P) : e (N p) = S p := by
    ext a t
    rfl
  have hs : ¬ Function.Surjective S := by
    intro h
    apply hbad
    intro y
    obtain ⟨p,hp⟩ := h (e y)
    exact ⟨p,e.injective ((he p).trans hp)⟩
  obtain ⟨Λ,hΛ,hz⟩ := exists_nonzero_witness_of_schur_failure W P (fun a => T (L a))
    (framedSchurForm W T v).flip.ker R (fun a => hsym _) hs
  refine ⟨Λ,hΛ,fun p => ?_⟩
  have h := schurWitnessEquation_apply W P (fun a => T (L a)) _ R Λ (fun a => hsym _) p
  rw [hz] at h
  exact h.symm

variable (C : W →ₗ[ℝ] E) (P : Submodule ℝ X) {G r : ℕ} (u : Fin G → X)
  (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
  (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))

/-- At every actual failed tuple in the fixed-rank pivot there is a
tuple of unit witnesses solving the very equations differentiated in
the joint incidence theorem. The directions and all ordered frame rows
may differ from their values at the reference point. -/
theorem failed_tuple_solves_movingJointSchur (T : C.ker →ₗ[ℝ] W) (v : Fin G → X)
    (hp : ∀ i, schurFramePivot ((kernelForm W C).flip (u i)) (framedSchurForm W T (v i)))
    (hl : ∀ i, finrank ℝ (framedSchurForm W T (v i)).ker = finrank ℝ (leftAt W C (u i)))
    (hr : ∀ i, finrank ℝ (framedSchurForm W T (v i)).flip.ker = finrank ℝ (rightAt W C (u i)))
    (hsym : ∀ q : W, ∀ w y : X, (q : LinearMap.BilinForm ℝ X) w y = (q : LinearMap.BilinForm ℝ X) y w)
    (hbad : ∀ i, ¬ Function.Surjective (framedSchurNormal W P T (v i))) :
    ∃ Λ ∈ normalizedSchurWitnesses G r, movingSchurFrameEquations W C P u L R Λ T v = 0 := by
  let Q := fun i => (kernelForm W C).flip (u i)
  let F := fun i => framedSchurForm W T (v i)
  let eL := fun i => algebraicSchurKernelEquiv (Q i) (F i) (hp i) (hl i)
  let eR := fun i => algebraicSchurKernelEquiv (Q i).flip (F i).flip ⟨(hp i).2,(hp i).1⟩ (hr i)
  let L' := fun i => (L i).map (eL i)
  let R' := fun i => (R i).map (eR i)
  choose Λ hn hΛ using fun i => framedSchurFailure_equation W P T (v i) (L' i) (R' i) hsym (hbad i)
  let Λ' := fun i => ‖Λ i‖⁻¹ • Λ i
  refine ⟨Λ',normalizeSchurWitnesses_mem Λ hn,?_⟩
  have hval (i : Fin G) (a t : Fin r) (B : C.ker →ₗ[ℝ] X →ₗ[ℝ] ℝ) :
      continuedSchurFrameReading (Q i) (F i) B (L i a) (R i t) = B (L' i a) (R' i t) :=
    continuedSchurFrameReading_at_equal_rank _ _ _ (hp i) (hl i) (hr i) _ _
  apply Prod.ext
  · ext i a t
    change continuedSchurFrameReading (Q i) (F i) (F i) (L i a) (R i t) = 0
    rw [hval]
    exact DFunLike.congr_fun (L' i a).property (R' i t : X)
  · ext i k
    let p := finBasis ℝ P k
    change (∑ a, ∑ t, (Λ' i a t) *
      continuedSchurFrameReading (Q i) (F i) (framedSchurForm W T (p : X)) (L i a) (R i t)) = 0
    calc
      _ = ∑ a, ∑ t, ‖Λ i‖⁻¹ * (Λ i a t *
          (T (L' i a) : LinearMap.BilinForm ℝ X) (p : X) (R' i t)) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro t _
        rw [hval]
        exact mul_assoc _ _ _
      _ = _ := by simp only [← Finset.mul_sum,hΛ i p,mul_zero]

abbrev OrderedSchurParameters :=
  CubicKernelCoordinates (C.ker →ₗ[ℝ] W) × (Fin G → CubicKernelCoordinates X)

set_option maxHeartbeats 800000 in
/-- A single open neighborhood of the frame and every direction, uniform
over the entire product of projective witnesses. True failures on the
equal-corank locus are covered by countably many smooth images of the
dimension supplied by the physical frame Jacobian. -/
theorem actual_projected_jointSchur_charts
    (hsym : ∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (hL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (hur : ∀ i, u i ∉ rightAt W C (u i)) (J : ℕ)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W v w) ≤ J) :
    ∃ (A : Set (OrderedSchurParameters (G := G) W C)) (I : Type) (_ : Countable I)
      (m : I → ℕ) (U : ∀ i, Set (Fin (m i) → ℝ)) (γ : ∀ i, (Fin (m i) → ℝ) → OrderedSchurParameters (G := G) W C),
      IsOpen A ∧ (cubicKernelCoordinatesEquiv _ C.ker.subtype,fun i => cubicKernelCoordinatesEquiv X (u i)) ∈ A ∧
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (γ i) (U i) ∧
        m i + G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (C.ker →ₗ[ℝ] W) + G*finrank ℝ X) ∧
      ∀ (T : C.ker →ₗ[ℝ] W) (v : Fin G → X),
        (cubicKernelCoordinatesEquiv _ T,fun i => cubicKernelCoordinatesEquiv X (v i)) ∈ A →
        (∀ i, finrank ℝ (framedSchurForm W T (v i)).ker = finrank ℝ (leftAt W C (u i))) →
        (∀ i, finrank ℝ (framedSchurForm W T (v i)).flip.ker = finrank ℝ (rightAt W C (u i))) →
        (∀ i, ¬ Function.Surjective (framedSchurNormal W P T (v i))) →
        (cubicKernelCoordinatesEquiv _ T,fun i => cubicKernelCoordinatesEquiv X (v i)) ∈ ⋃ i, γ i '' U i := by
  classical
  let S := OrderedSchurParameters (G := G) W C
  let H := SchurNormalArray G r
  let e := ContinuousLinearEquiv.prodAssoc ℝ (CubicKernelCoordinates (C.ker →ₗ[ℝ] W))
    (Fin G → CubicKernelCoordinates X) H
  let center : S := (cubicKernelCoordinatesEquiv _ C.ker.subtype,fun i => cubicKernelCoordinatesEquiv X (u i))
  let domain := e ⁻¹' movingJointDomain (r := r) W C u
  let f := movingJointSchurEquations W C P u L R ∘ e
  let cost := G*(finrank ℝ P-(J+G*r+1))
  let budget := finrank ℝ (C.ker →ₗ[ℝ] W) + G*finrank ℝ X
  have hd : IsOpen domain := (movingJointDomain_open W C u).preimage e.continuous
  have hc (Λ : H) : (center,Λ) ∈ domain := movingJointDomain_origin W C u Λ
  have hf : ContinuousOn f domain := (movingJointEquations_smooth W C P u L R).continuousOn.comp
    e.continuous.continuousOn (fun _ h => h)
  have hc' (Λ : H) (hΛ : Λ ∈ normalizedSchurWitnesses G r) (hz : f (center,Λ) = 0) :
      ∃ (N : Set (S × H)) (m : ℕ) (U : Set (Fin m → ℝ)) (γ : (Fin m → ℝ) → S × H),
        IsOpen N ∧ (center,Λ) ∈ N ∧ IsOpen U ∧ ContDiffOn ℝ ∞ γ U ∧
        m+cost ≤ budget ∧ N ∩ f ⁻¹' {0} ⊆ γ '' U := by
    have hbad (i : Fin G) :
        schurWitnessEquation W P (fun a => ((L i a : C.ker) : W)) (rightAt W C (u i)) (R i) (Λ i) = 0 := by
      apply (finBasis ℝ P).ext
      intro k
      rw [← movingJointSchur_center_witness W C P u L R Λ hsym i k]
      exact congrArg (fun z : SchurNormalArray G r × (Fin G → Fin (finrank ℝ P) → ℝ) => z.2 i k) hz
    obtain ⟨N,m,U,γ,hN,hcN,hU,hγ,hdim,hcover⟩ := movingJointSchur_incidence_chart
      W C P u L R Λ hsym hL hR hW hn hur (normalizedSchurWitnesses_ne_zero hΛ) J hdouble hbad
    refine ⟨e ⁻¹' N,m,U,e.symm ∘ γ,hN.preimage e.continuous,hcN,hU,
      e.symm.contDiff.comp_contDiffOn hγ,hdim,?_⟩
    intro z hz
    obtain ⟨p,hp,he⟩ := hcover (show e z ∈ N ∩ (movingJointSchurEquations W C P u L R) ⁻¹' {0}
      from ⟨hz.1,hz.2⟩)
    exact ⟨p,hp,(congrArg e.symm he).trans (e.symm_apply_apply z)⟩
  obtain ⟨A,I,m,U,γ,hA,hcA,hI,hγ,hcover⟩ := compact_witness_projected_charts center
    (normalizedSchurWitnesses G r) (normalizedSchurWitnesses_compact G r) domain hd
    (fun Λ _ => hc Λ) f hf cost budget hc'
  let d : S → S × H := fun z => (z,0)
  have hd' : Continuous d := continuous_id.prodMk continuous_const
  refine ⟨A ∩ d ⁻¹' domain,I,hI.to_subtype,m,U,γ,hA.inter (hd.preimage hd'),⟨hcA,hc 0⟩,hγ,?_⟩
  intro T v hv hl hr hbad
  have hp (i : Fin G) : schurFramePivot ((kernelForm W C).flip (u i)) (framedSchurForm W T (v i)) := by
    have h := mem_iInter.mp hv.2 i
    change schurFramePivot ((kernelForm W C).flip (u i))
      (framedSchurForm W ((cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _ T))
        ((cubicKernelCoordinatesEquiv X).symm (cubicKernelCoordinatesEquiv X (v i)))) at h
    simpa only [LinearEquiv.symm_apply_apply] using h
  obtain ⟨Λ,hΛ,hz⟩ := failed_tuple_solves_movingJointSchur W C P u L R T v hp hl hr hsym hbad
  apply hcover _ hv.1
  refine ⟨Λ,hΛ,?_⟩
  change movingSchurFrameEquations W C P u L R Λ
    ((cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _ T))
    (fun i => (cubicKernelCoordinatesEquiv X).symm (cubicKernelCoordinatesEquiv X (v i))) = 0
  simpa only [LinearEquiv.symm_apply_apply] using hz

end Material

end CriticalEmbedding.SignedPencils.P03
