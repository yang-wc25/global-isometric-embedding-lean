import CriticalEmbedding.Installation.PulsePhysicalStage

/-! # Coordinate consistency of the physical pulse

A change of source coordinates acts jointly on the old first derivative
and the covector of the physical phase. The tangent lift is determined
intrinsically by its tangent range and all its pairings. Consequently
the same signed-amplitude physical pulse pulls back under a general
coordinate parametrization with invertible differential.
-/

set_option autoImplicit false
noncomputable section
namespace CriticalEmbedding.Installation.PulseChartConsistency
open PulsePhysicalStage TangentPrimitive
open Set Filter Manifold
open scoped ContDiff Topology

variable {D E V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem lifted_pair (A : E →L[ℝ] V) (ξ : StrongDual ℝ E) (hA : Function.Injective A) (v : E) :
    inner ℝ (A v) (dualTangentLift A ξ) = ξ v := by
  simpa only [coefficient,A.fderiv] using
    coefficient_pair (fun x => A x) (fun _ => ξ) 0 v (by simpa only [A.fderiv] using hA)

/-- All tangent pairings, together with membership in the actual range,
determine the same ambient vector after a general invertible coordinate
change. No orthogonality of the coordinate change is required. -/
theorem dual_lift_reparametrize (A : E →L[ℝ] V) (C : D →L[ℝ] E) (ξ : StrongDual ℝ E)
    (hA : Function.Injective A) (hC : Function.Bijective C) :
    dualTangentLift (A.comp C) (ξ.comp C) = dualTangentLift A ξ := by
  let u := dualTangentLift (A.comp C) (ξ.comp C)
  let v := dualTangentLift A ξ
  have hu : u ∈ LinearMap.range A.toLinearMap := by
    obtain ⟨d,hd⟩ := dualTangentLift_mem_range (A.comp C) (ξ.comp C)
    exact ⟨C d,hd⟩
  have hv := dualTangentLift_mem_range A ξ
  obtain ⟨e,he⟩ := (LinearMap.range A.toLinearMap).sub_mem hu hv
  have hpair (b : E) : inner ℝ (A b) (u-v) = 0 := by
    obtain ⟨d,rfl⟩ := hC.surjective b
    rw [inner_sub_right]
    have h₁ := lifted_pair (A.comp C) (ξ.comp C) (hA.comp hC.injective) d
    have h₂ := lifted_pair A ξ hA (C d)
    exact sub_eq_zero.mpr (h₁.trans h₂.symm)
  have hz : inner ℝ (u-v) (u-v) = 0 := by
    change A e = u-v at he
    exact (congrArg (fun t => inner ℝ t (u-v)) he).symm.trans (hpair e)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)

/-- The whole physical position on an overlap, including the old
dual tangent companion, uses one actual map, phase and acceleration. -/
theorem physicalMap_reparametrize (F : X → Y) (T : ℝ) (K : X × ℝ → Y) (a ψ : X → ℝ)
    (r : {b : ℝ // 0<b}) (μ : ℝ) (χ : X → X) (x : X)
    (hF : DifferentiableAt ℝ F (χ x)) (hψ : DifferentiableAt ℝ ψ (χ x))
    (hχ : DifferentiableAt ℝ χ x) (hi : Function.Injective (fderiv ℝ F (χ x)))
    (hb : Function.Bijective (fderiv ℝ χ x)) :
    physicalMap (F ∘ χ) T (fun z => K (χ z.1,z.2)) (a ∘ χ) (ψ ∘ χ) r μ x =
      physicalMap F T K a ψ r μ (χ x) := by
  unfold physicalMap ParameterizedTangent.position coefficient
  rw [fderiv_comp x hF hχ,fderiv_comp x hψ hχ,dual_lift_reparametrize _ _ _ hi hb]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The actual coordinate representative on a physical chart. Only scalar
profiles and the ambient vector field are pulled back in the material variable. -/
def chartMap (F : M → Y) (T : ℝ) (K : M × ℝ → Y) (a ψ : M → ℝ)
    (r : {b : ℝ // 0<b}) (μ : ℝ) (e : OpenPartialHomeomorph M X) : X → Y :=
  physicalMap (F ∘ e.symm) T (fun z => K (e.symm z.1,z.2)) (a ∘ e.symm) (ψ ∘ e.symm) r μ

/-- The two maximal charts may have arbitrary transition differential. The
atlas supplies its bijectivity and the eventual inverse identities. -/
theorem chartMap_agrees (F : M → Y) (T : ℝ) (K : M × ℝ → Y) (a ψ : M → ℝ)
    (r : {b : ℝ // 0<b}) (μ : ℝ) (e d : OpenPartialHomeomorph M X) (x : M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M) (xe : x ∈ e.source) (xd : x ∈ d.source)
    (hF : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,Y) F x)
    (hψ : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ψ x)
    (hi : Function.Injective (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) F x)) :
    chartMap F T K a ψ r μ e (e x) = chartMap F T K a ψ r μ d (d x) := by
  have chartD (g : OpenPartialHomeomorph M X) (hg : g ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M) :
      g.MDifferentiable 𝓘(ℝ,X) 𝓘(ℝ,X) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hg).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hg).mdifferentiableOn (by simp)⟩
  let χ := e.symm.trans d
  have hxχ : e x ∈ χ.source := by
    refine ⟨e.map_source xe,?_⟩
    change e.symm (e x) ∈ d.source
    rwa [e.left_inv xe]
  have hχ := (chartD e he).symm.trans (chartD d hd)
  have hχ' : DifferentiableAt ℝ χ (e x) := mdifferentiableAt_iff_differentiableAt.mp (hχ.mdifferentiableAt hxχ)
  have hχb := hχ.mfderiv_bijective hxχ
  rw [mfderiv_eq_fderiv] at hχb
  have hb : Function.Bijective (fderiv ℝ χ (e x)) := hχb
  have heq : χ (e x) = d x := by change d (e.symm (e x)) = d x; rw [e.left_inv xe]
  have hdinv := (chartD d hd).mdifferentiableAt_symm (d.map_source xd)
  have hF' : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,Y) F (d.symm (d x)) := by rwa [d.left_inv xd]
  have hψ' : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ψ (d.symm (d x)) := by rwa [d.left_inv xd]
  have hFd := mdifferentiableAt_iff_differentiableAt.mp (hF'.comp (d x) hdinv)
  have hψd := mdifferentiableAt_iff_differentiableAt.mp (hψ'.comp (d x) hdinv)
  have hi' : Function.Injective (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) F (d.symm (d x))) := by rwa [d.left_inv xd]
  have hid := hi'.comp ((chartD d hd).symm.mfderiv_injective (d.map_source xd))
  have hfde := mfderiv_comp (d x) hF' hdinv
  rw [mfderiv_eq_fderiv] at hfde
  have hid' : Function.Injective (fderiv ℝ (F ∘ d.symm) (d x)) := by
    change Function.Injective ((mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) F (d.symm (d x))).comp
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) d.symm (d x))) at hid
    rw [← hfde] at hid
    exact hid
  have hloc : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ d.source := by
    apply ((chartD e he).mdifferentiableAt_symm (e.map_source xe)).continuousAt.tendsto
    exact d.open_source.mem_nhds (by simpa only [e.left_inv xe] using xd)
  have hchart {W : Type} (f : M → W) :
      ((f ∘ d.symm) ∘ χ) =ᶠ[𝓝 (e x)] (f ∘ e.symm) := by
    filter_upwards [hloc] with z hz
    change f (d.symm (d (e.symm z))) = f (e.symm z)
    rw [d.left_inv hz]
  have hG := (hchart F).fderiv_eq (𝕜 := ℝ)
  have hξ := (hchart ψ).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (e x) (heq ▸ hFd) hχ',heq] at hG
  rw [fderiv_comp (e x) (heq ▸ hψd) hχ',heq] at hξ
  simp only [chartMap,physicalMap,PulseStage.normalPosition,PulseStage.profile,
    ParameterizedTangent.position,ParameterizedTangent.reading,PulseStage.companion,coefficient,
    Function.comp_apply,e.left_inv xe,d.left_inv xd,← hG,← hξ,dual_lift_reparametrize _ _ _ hid' hb]

/-- All maximal-chart representatives of this same physical pulse determine
a unique ambient-valued map on the manifold, including the empty manifold. -/
theorem existsUnique_physical_pulse [IsManifold 𝓘(ℝ,X) ∞ M]
    (F : M → Y) (T : ℝ) (K : M × ℝ → Y) (a ψ : M → ℝ)
    (r : {b : ℝ // 0<b}) (μ : ℝ) (hF : MDifferentiable 𝓘(ℝ,X) 𝓘(ℝ,Y) F)
    (hψ : MDifferentiable 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ψ)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) F x)) :
    ∃! G : M → Y, ∀ x (e : OpenPartialHomeomorph M X),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M → x ∈ e.source →
      G x = chartMap F T K a ψ r μ e (e x) := by
  let G := fun x : M => chartMap F T K a ψ r μ (chartAt X x) (chartAt X x x)
  refine ⟨G,?_,?_⟩
  · intro x e he hx
    exact chartMap_agrees F T K a ψ r μ (chartAt X x) e x
      (IsManifold.chart_mem_maximalAtlas x) he (mem_chart_source X x) hx (hF x) (hψ x) (hi x)
  · intro g hg
    funext x
    exact hg x (chartAt X x) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source X x)

#print axioms existsUnique_physical_pulse
#print axioms chartMap_agrees
#print axioms dual_lift_reparametrize
#print axioms physicalMap_reparametrize
end CriticalEmbedding.Installation.PulseChartConsistency
