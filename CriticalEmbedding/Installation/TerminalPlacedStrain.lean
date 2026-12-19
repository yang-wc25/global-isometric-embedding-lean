import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Convergence.PhysicalPacketTransitions

/-!
# Strain of a placed field on the active chart supports

The finite sum of the weighted fields is the original field. Differentiating
that sum keeps the derivatives of the individual cutoffs. Off a closed support
the corresponding germ, and hence its entire linear strain, vanishes.
-/

noncomputable section

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence

variable {n : ℕ} {M κ : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype κ]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

/-- The complete placed field can be split over the funded rooms while its
sum and its physical strain on both tangent arguments remain equal. -/
theorem native_funded_room_split_placed
    (part : SmoothPartitionOfUnity κ IM M (univ : Set M))
    (P : Convergence.QuarticMeanField n M) (F₀ : M → Target) (σ₀ : ℝ) :
    ∃ Q₀ : κ → Convergence.QuarticMeanField n M,
      (∀ a x, (Q₀ a).field x = part a x • P.field x) ∧
      (∀ a, tsupport (Q₀ a).field ⊆ tsupport (part a) ∩ tsupport P.field) ∧
      (∑ a, (Q₀ a).field) = P.field ∧
      ∀ x : M, ∀ v w : TangentSpace IM x,
        linearStrain (I:=IM) σ₀ F₀ P.field x v w =
          ∑ a, linearStrain (I:=IM) σ₀ F₀ (Q₀ a).field x v w := by
  classical
  let pieces (a : κ) : Convergence.QuarticMeanField n M :=
    ⟨fun x => part a x • P.field x, (part a).contMDiff.smul P.smooth⟩
  have support (a : κ) : tsupport (pieces a).field ⊆ tsupport (part a) ∩ tsupport P.field := by
    apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
    intro x hx
    have nonzero : part a x • P.field x ≠ 0 := hx
    exact ⟨subset_tsupport _ (fun h => nonzero (by rw [h,zero_smul])),
      subset_tsupport _ (fun h => nonzero (by rw [h,smul_zero]))⟩
  have whole : (∑ a, (pieces a).field) = P.field := by
    funext x
    have total : (∑ a, part a x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (mem_univ x)
    rw [Finset.sum_apply]
    change (∑ a, part a x • P.field x) = P.field x
    rw [← Finset.sum_smul,total,one_smul]
  refine ⟨pieces,fun _ _ => rfl,support,whole,?_⟩
  intro x v w
  have distributed := (CriticalEmbedding.Endpoint.finite_normal_mean_strain Finset.univ pieces F₀ σ₀).2 x v w
  rw [whole] at distributed
  exact distributed

#print axioms native_funded_room_split_placed

/-- Only the topological support of the weight is needed to retain a term.
In particular, no disjointness or pointwise bound on the derivatives of the
individual weights is required. -/
theorem native_funded_room_active_strain
    (part : SmoothPartitionOfUnity κ IM M (univ : Set M))
    (P : QuarticMeanField n M) (F₀ : M → Target) (σ₀ : ℝ)
    (x : M) (v w : TangentSpace IM x) :
    linearStrain (I := IM) σ₀ F₀ P.field x v w =
      ∑ i ∈ Finset.univ.filter (fun i => x ∈ tsupport (part i)),
        linearStrain (I := IM) σ₀ F₀ (fun z => part i z • P.field z) x v w := by
  obtain ⟨Q,read,body,_,strain⟩ := native_funded_room_split_placed part P F₀ σ₀
  rw [strain x v w]
  let active := Finset.univ.filter (fun i => x ∈ tsupport (part i))
  trans ∑ i ∈ active, linearStrain (I := IM) σ₀ F₀ (Q i).field x v w
  · symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi inactive
    have away : x ∉ tsupport (Q i).field := fun hit =>
      inactive (Finset.mem_filter.mpr ⟨hi,(body i hit).1⟩)
    have germ : (Q i).field =ᶠ[𝓝 x] (fun _ => (0 : Target)) :=
      notMem_tsupport_iff_eventuallyEq.mp away
    have zero : actualVelocity (I := IM) (Q i).field x = 0 := by
      have deriv := germ.mfderiv_eq (I := IM) (I' := 𝓘(ℝ,Target))
      unfold actualVelocity
      rw [deriv]
      simp
    change σ₀⁻¹ * (inner ℝ _ (actualVelocity (I := IM) (Q i).field x w) +
      inner ℝ (actualVelocity (I := IM) (Q i).field x v) _) = 0
    simp [zero]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [show (Q i).field = (fun z => part i z • P.field z) from funext (read i)]

#print axioms native_funded_room_active_strain

/-- Observer coordinates retain the exact kernel remainder of the placed
normal mean on the same two transported tangent arguments. -/
theorem native_placed_observer_kernel_balance
    {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {k₀ : ℕ} {F₀ : M → CriticalEmbedding.E (criticalDim n)} {σ₀ : ℝ}
    (owner observer : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (chartData : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S₀ k₀ F₀ owner σ₀)
    (P : Convergence.QuarticMeanField n M)
    (hOwner : owner ∈ IsManifold.maximalAtlas IM ∞ M)
    (hObserver : observer ∈ IsManifold.maximalAtlas IM ∞ M)
    (hF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₀) (hσ : σ₀ ≠ 0)
    (y : Model) (hy : y ∈ observer.target) (samePoint : observer.symm y ∈ owner.source)
    (active : owner (observer.symm y) ∈ chartData.domain)
    (placed : P.field ∘ (owner.symm : Model → M) =ᶠ[𝓝 (owner (observer.symm y))] chartData.position)
    (v₁ v₂ : Model) :
    let coord := (owner : M → Model) ∘ (observer.symm : Model → M)
    let tensor := chartData.stress.symm (symmetricSquareProduct Model
      (fderiv ℝ coord y v₁) (fderiv ℝ coord y v₂))
    quarticPacketComponent observer v₁ v₂ (linearStrain (I:=IM) σ₀ F₀ P.field) y +
      chartData.forcing (coord y) (chartData.kernelPart (coord y) tensor) =
      chartData.forcing (coord y) tensor := by
  intro coord tensor
  have trans := Convergence.quarticPacketComponent_chart_transition owner observer hOwner hObserver
    (linearStrain (I:=IM) σ₀ F₀ P.field) y v₁ v₂ hy samePoint
  have ownRead := chartData.strain (P:=P) hOwner hF hσ active placed
    (fderiv ℝ coord y v₁) (fderiv ℝ coord y v₂)
  exact (congrArg (fun t : ℝ => t + chartData.forcing (coord y)
    (chartData.kernelPart (coord y) tensor)) (trans.trans ownRead)).trans (sub_add_cancel _ _)

#print axioms native_placed_observer_kernel_balance

/-- Sum the actual active fields in the observer chart. The only term
left over is the original row-kernel reading in the owner chart, evaluated
on both transported tangent directions. -/
theorem native_active_observer_kernel_balance
    {S₀ : Type*} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {k₀ : ℕ} {F₀ : M → CriticalEmbedding.E (criticalDim n)} {σ₀ : ℝ}
    (owner observer : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (chartData : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S₀ k₀ F₀ owner σ₀)
    (part : SmoothPartitionOfUnity κ IM M (univ : Set M))
    (P : Convergence.QuarticMeanField n M)
    (hOwner : owner ∈ IsManifold.maximalAtlas IM ∞ M)
    (hObserver : observer ∈ IsManifold.maximalAtlas IM ∞ M)
    (hF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₀) (hσ : σ₀ ≠ 0)
    (y : Model) (hy : y ∈ observer.target) (samePoint : observer.symm y ∈ owner.source)
    (active : owner (observer.symm y) ∈ chartData.domain)
    (placed : P.field ∘ (owner.symm : Model → M) =ᶠ[𝓝 (owner (observer.symm y))] chartData.position)
    (v₁ v₂ : Model) :
    let coord := (owner : M → Model) ∘ (observer.symm : Model → M)
    let tensor := chartData.stress.symm (symmetricSquareProduct Model
      (fderiv ℝ coord y v₁) (fderiv ℝ coord y v₂))
    (∑ i ∈ Finset.univ.filter (fun i => observer.symm y ∈ tsupport (part i)),
      quarticPacketComponent observer v₁ v₂
        (linearStrain (I:=IM) σ₀ F₀ (fun z => part i z • P.field z)) y) +
      chartData.forcing (coord y) (chartData.kernelPart (coord y) tensor) =
      chartData.forcing (coord y) tensor := by
  intro coord tensor
  have split := native_funded_room_active_strain part P F₀ σ₀ (observer.symm y)
    (inverseChartTangent observer y v₁) (inverseChartTangent observer y v₂)
  have total := native_placed_observer_kernel_balance owner observer chartData P
    hOwner hObserver hF hσ y hy samePoint active placed v₁ v₂
  exact (congrArg (fun t : ℝ => t + chartData.forcing (coord y)
    (chartData.kernelPart (coord y) tensor)) split.symm).trans total

#print axioms native_active_observer_kernel_balance

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
