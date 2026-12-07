import CriticalEmbedding.SignedPencils.P03.ImmersedProjectiveStrata
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Pull back the actual fiber charts along arbitrary smooth material data

The data map need not be transverse to its base strata. The left inverse
of each actual immersed base chart extends its coordinates to an open
ambient neighborhood. Composing with the original data map uses only
the material coordinates and the fiber variables. The final submersion
calculation excludes these images in the original parameter ball.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module MeasureTheory
open GlobalEmbedding.Paper
open scoped ContDiff

section BasePullback

variable {X M Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The pullback of a family over one immersed data stratum has the
same number of fiber variables. No rank condition is placed on `data`.
The equation in the conclusion retains the original material point. -/
theorem immersed_data_pullback_countable_charts {a k : ℕ}
    (V : Set (Fin a → ℝ)) (hV : IsOpen V) (γ : (Fin a → ℝ) → X)
    (hγ : ContDiffOn ℝ ∞ γ V) (hi : ∀ z ∈ V, Function.Injective (fderiv ℝ γ z))
    (B : Set ((Fin a → ℝ) × (Fin k → ℝ))) (hB : IsOpen B)
    (fiber : ((Fin a → ℝ) × (Fin k → ℝ)) → Y) (hf : ContDiffOn ℝ ∞ fiber B)
    (D : Set M) (hD : IsOpen D) (data : M → X) (hdata : ContDiffOn ℝ ∞ data D) :
    ∃ (T : Set V) (U : T → Set (M × (Fin k → ℝ)))
      (Ψ : T → (M × (Fin k → ℝ)) → Y),
      T.Countable ∧ (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (Ψ i) (U i)) ∧
      ∀ x ∈ D, ∀ z ∈ V, ∀ t : Fin k → ℝ,
        (z,t) ∈ B → data x = γ z →
          ∃ i, (x,t) ∈ U i ∧ Ψ i (x,t) = fiber (z,t) := by
  classical
  choose c V' O ρ π hdim hV' hcenter hsub hO hρ honto himage hπ hleft using
    fun z : V => immersed_branch_local_coordinates V hV γ hγ z.property (hi z z.property)
  obtain ⟨T,hT,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable V' hV'
  let θ (i : V) (w : M × (Fin k → ℝ)) := (π i (data w.1),w.2)
  let U (i : V) : Set (M × (Fin k → ℝ)) :=
    {w | w.1 ∈ D ∧ data w.1 ∈ O i ∧ θ i w ∈ B}
  let Ψ (i : V) := fiber ∘ θ i
  have hθ (i : V) (w : M × (Fin k → ℝ))
      (hw : w.1 ∈ D) (ho : data w.1 ∈ O i) : ContDiffAt ℝ ∞ (θ i) w := by
    have hd : ContDiffAt ℝ ∞ (fun p : M × (Fin k → ℝ) => data p.1) w :=
      (hdata.contDiffAt (hD.mem_nhds hw)).comp w contDiffAt_fst
    exact (((hπ i).contDiffAt ((hO i).mem_nhds ho)).comp w hd).prodMk contDiffAt_snd
  have hU (i : V) : IsOpen (U i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hd : ContinuousAt (fun p : M × (Fin k → ℝ) => data p.1) w :=
      (hdata.continuousOn.continuousAt (hD.mem_nhds hw.1)).comp continuousAt_fst
    have hmem : ∀ᶠ p : M × (Fin k → ℝ) in 𝓝 w, p.1 ∈ D :=
      continuousAt_fst.eventually (hD.mem_nhds hw.1)
    change ∀ᶠ p : M × (Fin k → ℝ) in 𝓝 w,
      p.1 ∈ D ∧ data p.1 ∈ O i ∧ θ i p ∈ B
    filter_upwards [hmem,hd.eventually ((hO i).mem_nhds hw.2.1),
      (hθ i w hw.1 hw.2.1).continuousAt.eventually (hB.mem_nhds hw.2.2)] with p hp hpo hpb
    exact ⟨hp,hpo,hpb⟩
  have hΨ (i : V) : ContDiffOn ℝ ∞ (Ψ i) (U i) := by
    intro w hw
    exact ((hf.contDiffAt (hB.mem_nhds hw.2.2)).comp w (hθ i w hw.1 hw.2.1)).contDiffWithinAt
  refine ⟨T,fun i => U i.val,fun i => Ψ i.val,hT,fun i => ⟨hU i.val,hΨ i.val⟩,?_⟩
  intro x hx z hz t hzt hdataz
  have hzcover : z ∈ ⋃ i ∈ T, V' i := by
    rw [hunion]
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hcenter ⟨z,hz⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hzcover
  obtain ⟨hiT,hzi⟩ := mem_iUnion.mp hi
  have him : γ z ∈ O i := by
    have hm : γ z ∈ γ '' V' i := mem_image_of_mem γ hzi
    rw [himage i] at hm
    exact hm.1
  have hcoord : θ i (x,t) = (z,t) := by
    apply Prod.ext
    · change π i (data x) = z
      rw [hdataz]
      exact hleft i z hzi
    · rfl
  have hdataO : data x ∈ O i := by rw [hdataz]; exact him
  have hB' : θ i (x,t) ∈ B := by rw [hcoord]; exact hzt
  refine ⟨⟨i,hiT⟩,⟨hx,hdataO,hB'⟩,?_⟩
  exact congrArg fiber hcoord

/-- The actual pullback set is covered in material-plus-fiber dimension.
The data-stratum dimension is not added a second time. -/
theorem immersed_data_pullback_image_cover {a k : ℕ}
    (V : Set (Fin a → ℝ)) (hV : IsOpen V) (γ : (Fin a → ℝ) → X)
    (hγ : ContDiffOn ℝ ∞ γ V) (hi : ∀ z ∈ V, Function.Injective (fderiv ℝ γ z))
    (B : Set ((Fin a → ℝ) × (Fin k → ℝ))) (hB : IsOpen B)
    (fiber : ((Fin a → ℝ) × (Fin k → ℝ)) → Y) (hf : ContDiffOn ℝ ∞ fiber B)
    (D : Set M) (hD : IsOpen D) (data : M → X) (hdata : ContDiffOn ℝ ∞ data D) :
    ∃ (T : Set V) (U : T → Set (M × (Fin k → ℝ)))
      (Ψ : T → (M × (Fin k → ℝ)) → M × Y),
      T.Countable ∧ (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (Ψ i) (U i)) ∧
      {w : M × Y | w.1 ∈ D ∧ ∃ z ∈ V, ∃ t : Fin k → ℝ,
        (z,t) ∈ B ∧ data w.1 = γ z ∧ w.2 = fiber (z,t)} ⊆ ⋃ i, Ψ i '' U i := by
  obtain ⟨T,U,f,hT,hcharts,hcover⟩ :=
    immersed_data_pullback_countable_charts V hV γ hγ hi B hB fiber hf D hD data hdata
  refine ⟨T,U,fun i w => (w.1,f i w),hT,
    fun i => ⟨(hcharts i).1,contDiff_fst.contDiffOn.prodMk (hcharts i).2⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,z,hz,t,hzt,hdataz,rfl⟩
  obtain ⟨i,hxi,he⟩ := hcover x hx z hz t hzt hdataz
  exact mem_iUnion.mpr ⟨i,(x,t),hxi,Prod.ext rfl he⟩

end BasePullback

section ParameterExclusion

/-- A real parameter submersion pulls an actual moving bad fiber image
back to a null set of parameters. All material and fiber dimensions
are counted before forgetting the material point. -/
theorem actual_parameter_fiber_image_null {p m a k : ℕ}
    (D : Set ((Fin p → ℝ) × (Fin m → ℝ))) (hD : IsOpen D)
    (F : ((Fin p → ℝ) × (Fin m → ℝ)) → (Fin k → ℝ)) (hF : ContDiffOn ℝ ∞ F D)
    (hsub : ∀ x ∈ D, Function.Surjective ((fderiv ℝ F x).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) (Fin m → ℝ))))
    (U : Set ((Fin m → ℝ) × (Fin a → ℝ))) (hU : IsOpen U)
    (fiber : ((Fin m → ℝ) × (Fin a → ℝ)) → (Fin k → ℝ))
    (hfiber : ContDiffOn ℝ ∞ fiber U) (hcost : m+a < k) :
    volume {q : Fin p → ℝ | ∃ x : Fin m → ℝ, ∃ z : Fin a → ℝ,
      (q,x) ∈ D ∧ (x,z) ∈ U ∧ F (q,x) = fiber (x,z)} = 0 := by
  let P := Fin p → ℝ
  let M := Fin m → ℝ
  let Z := Fin a → ℝ
  let E := (P × M) × Z
  let material : E → M × Z := fun w => (w.1.2,w.2)
  let O : Set E := {w | w.1 ∈ D ∧ material w ∈ U}
  let equation : E → (Fin k → ℝ) := fun w => F w.1 - fiber (material w)
  let project : E → P := fun w => w.1.1
  let bad : Set E := {w | w ∈ O ∧ equation w = 0}
  have hmaterial : ContDiff ℝ ∞ material :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hO : IsOpen O := (hD.preimage continuous_fst).inter
    (hU.preimage hmaterial.continuous)
  have hEq : ContDiffOn ℝ ∞ equation O :=
    (hF.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)).sub
      (hfiber.comp hmaterial.contDiffOn (fun _ hw => hw.2))
  have hproject : ContDiff ℝ ∞ project := contDiff_fst.comp contDiff_fst
  have hnull : volume (project '' bad) = 0 := by
    apply avoidance_image_null_of_locally_null volume bad project
    intro w hw
    let inc := (ContinuousLinearMap.inl ℝ (P × M) Z).comp (ContinuousLinearMap.inl ℝ P M)
    let derivParam := (fderiv ℝ F w.1).comp (ContinuousLinearMap.inl ℝ P M)
    have hpartial : (fderiv ℝ equation w).comp inc = derivParam := by
      have hpair : HasFDerivAt (fun q : P => (q,w.1.2))
          (ContinuousLinearMap.inl ℝ P M) w.1.1 :=
        (hasFDerivAt_id w.1.1).prodMk (hasFDerivAt_const w.1.2 w.1.1)
      have hemb : HasFDerivAt (fun q : P => ((q,w.1.2),w.2)) inc w.1.1 :=
        hpair.prodMk (hasFDerivAt_const w.2 w.1.1)
      have hfull := ((hEq.contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)).hasFDerivAt.comp w.1.1 hemb
      have hparam := ((hF.contDiffAt (hD.mem_nhds hw.1.1)).differentiableAt (by simp)).hasFDerivAt.comp w.1.1 hpair
      have hd : HasFDerivAt (fun q : P => F (q,w.1.2) - fiber (w.1.2,w.2)) derivParam w.1.1 := by
        have h := hparam.sub (hasFDerivAt_const (fiber (w.1.2,w.2)) w.1.1)
        rw [sub_zero] at h
        exact h
      change HasFDerivAt (fun q : P => F (q,w.1.2) - fiber (w.1.2,w.2))
        ((fderiv ℝ equation w).comp inc) w.1.1 at hfull
      exact hfull.unique hd
    have honto : Function.Surjective (fderiv ℝ equation w) := by
      intro y
      obtain ⟨v,hv⟩ := hsub w.1 hw.1.1 y
      exact ⟨inc v,(DFunLike.congr_fun hpartial v).trans hv⟩
    have hr : finrank ℝ (fderiv ℝ equation w).range = k := by
      rw [LinearMap.range_eq_top.mpr honto,finrank_top]
      simp
    have hc : finrank ℝ E < p + finrank ℝ (fderiv ℝ equation w).range := by
      simp only [E,P,M,Z,Module.finrank_prod,Module.finrank_pi, Fintype.card_fin,
        Module.finrank_self,mul_one,hr]
      omega
    obtain ⟨V,hV,hwV,_,hmeasure⟩ :=
      avoidance_euclidean_local_projection_null hO hEq hproject.contDiffOn hw.1 hw.2 hc
    refine ⟨V,hV,hwV,measure_mono_null ?_ hmeasure⟩
    rintro y ⟨z,⟨hz,hzV⟩,rfl⟩
    exact ⟨z,⟨hzV,hz.2⟩,rfl⟩
  have he : {q : Fin p → ℝ | ∃ x : Fin m → ℝ, ∃ z : Fin a → ℝ,
      (q,x) ∈ D ∧ (x,z) ∈ U ∧ F (q,x) = fiber (x,z)} = project '' bad := by
    ext q
    constructor
    · rintro ⟨x,z,hD',hU',he⟩
      exact ⟨((q,x),z),⟨⟨hD',hU'⟩,sub_eq_zero.mpr he⟩,rfl⟩
    · rintro ⟨⟨⟨q,x⟩,z⟩,⟨⟨hD',hU'⟩,he⟩,rfl⟩
      exact ⟨x,z,hD',hU',sub_eq_zero.mp he⟩
  rwa [he]

/-- Countably many actual charts and arbitrary small open parameter
neighborhoods are handled by one election in the original parameter
space. This does not choose a separate parameter at each material mark. -/
theorem exists_parameter_avoiding_actual_fibers {p m k : ℕ} {I : Type*} [Countable I]
    (D : Set ((Fin p → ℝ) × (Fin m → ℝ))) (hD : IsOpen D)
    (F : ((Fin p → ℝ) × (Fin m → ℝ)) → (Fin k → ℝ)) (hF : ContDiffOn ℝ ∞ F D)
    (hsub : ∀ x ∈ D, Function.Surjective ((fderiv ℝ F x).comp
      (ContinuousLinearMap.inl ℝ (Fin p → ℝ) (Fin m → ℝ))))
    (a : I → ℕ) (U : ∀ i, Set ((Fin m → ℝ) × (Fin (a i) → ℝ)))
    (hU : ∀ i, IsOpen (U i))
    (fiber : ∀ i, ((Fin m → ℝ) × (Fin (a i) → ℝ)) → (Fin k → ℝ))
    (hfiber : ∀ i, ContDiffOn ℝ ∞ (fiber i) (U i)) (hcost : ∀ i, m+a i < k)
    (O : Set (Fin p → ℝ)) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ q ∈ O, ∀ i x z, (q,x) ∈ D → (x,z) ∈ U i → F (q,x) ≠ fiber i (x,z) := by
  let bad (i : I) : Set (Fin p → ℝ) := {q | ∃ x z,
    (q,x) ∈ D ∧ (x,z) ∈ U i ∧ F (q,x) = fiber i (x,z)}
  have hnull (i : I) : volume (bad i) = 0 :=
    actual_parameter_fiber_image_null D hD F hF hsub (U i) (hU i) (fiber i) (hfiber i) (hcost i)
  have hgood (i : I) : ∀ᵐ q : Fin p → ℝ, q ∉ bad i := by
    apply ae_iff.mpr
    have he : {q : Fin p → ℝ | ¬ q ∉ bad i} = bad i := by
      ext q
      exact not_not
    rw [he]
    exact hnull i
  have hall : ∀ᵐ q : Fin p → ℝ, ∀ i, q ∉ bad i := ae_all_iff.mpr hgood
  obtain ⟨q,hq,havoid⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (hO.measure_pos volume hne).ne' (ae_restrict_of_ae hall)
  refine ⟨q,hq,?_⟩
  intro i x z hD' hU' he
  exact havoid i ⟨x,z,hD',hU',he⟩

end ParameterExclusion

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.immersed_data_pullback_countable_charts
#print axioms CriticalEmbedding.SignedPencils.P03.actual_parameter_fiber_image_null
#print axioms CriticalEmbedding.SignedPencils.P03.exists_parameter_avoiding_actual_fibers
