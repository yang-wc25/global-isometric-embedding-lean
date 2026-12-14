import CriticalEmbedding.Feedback.SlowSynthesis
import CriticalEmbedding.Feedback.ActiveSlowPair

/-! Keep the actual mask of each visit when paying the two slow
fields. Outside its support both quadratures vanish as germs. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



variable {h : ℕ}


variable {I : Type*} [Fintype I]

theorem slot_zero_of_germ
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E k →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E k)
    (C : X → X) (T : X → StrongDual ℝ S) (x : X)
    (zero : C =ᶠ[𝓝 x] fun _ => 0) (off : T x = 0) :
    registeredSlotVector j met μ G frame strength C T x = 0 := by
  have eq : homogeneousStress j G C x = homogeneousStress j G (fun _ => 0) x := by
    unfold homogeneousStress packetLeviCivitaForm
    simp only [zero.fderiv_eq,zero.eq_of_nhds]
  simp only [registeredSlotVector,eq,homogeneousStress_zero,off,zero.eq_of_nhds,
    smul_zero,sub_zero,map_zero,metricRowCoefficient,ContinuousLinearMap.zero_comp,add_zero]

#print axioms slot_zero_of_germ

theorem slot_pair_off
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E k →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E k)
    (e : OpenPartialHomeomorph M X) (Ω : Set X)
    (χ : X → ℝ) (cov : X → X × X) (carrier : X → ℂ) (F H : M → Y)
    (placed : RegisteredSlotRepresentatives j met μ G frame strength e Ω χ cov carrier 0 0 F H)
    {x : X} (inside : Ω ∈ 𝓝 x) (absent : x ∉ tsupport χ) :
    (F ∘ (e.symm : X → M)) =ᶠ[𝓝 x] 0 ∧ (H ∘ (e.symm : X → M)) =ᶠ[𝓝 x] 0 := by
  have dead : ∀ᶠ y in 𝓝 x, y ∉ tsupport χ :=
    (show IsClosed (tsupport χ) from isClosed_closure).isOpen_compl.mem_nhds absent
  have zero (y : X) (hy : y ∉ tsupport χ) (A : X → X) :
      (fun z => χ z • A z) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [hz,Pi.zero_apply,zero_smul]
  constructor
  · filter_upwards [inside,dead] with y hy off
    exact (placed.1 hy).trans
      (slot_zero_of_germ j met μ G frame strength _ _ y (zero y off _) (by simp))
  · filter_upwards [inside,dead] with y hy off
    exact (placed.2 hy).trans
      (slot_zero_of_germ j met μ G frame strength _ _ y (zero y off _) (by simp))

#print axioms slot_pair_off


theorem masked_slow_positions {J : ℕ} {d : Pos} {O : Set X} (op : IsOpen O)
    (c : X) (ξ : StrongDual ℝ X) (χ : I → X → ℝ)
    (count : ℕ) (gain : ℝ) (ok : |gain| ≤ 1)
    (e : OpenPartialHomeomorph M X) (F H : I → M → Y)
    {K : ℝ} (kn : 0 ≤ K)
    (paid : ∀ i, SlowPair J d c ξ O (F i ∘ (e.symm : X → M)) (H i ∘ (e.symm : X → M)) K)
    (few : ∀ x ∈ O, (Finset.univ.filter fun i => x ∈ tsupport (χ i)).card ≤ count)
    (off : ∀ i, ∀ x ∈ O, x ∉ tsupport (χ i) →
      (F i ∘ (e.symm : X → M)) =ᶠ[𝓝 x] 0 ∧ (H i ∘ (e.symm : X → M)) =ᶠ[𝓝 x] 0) :
    SlowPair J d c ξ O ((gain • ∑ i, F i) ∘ (e.symm : X → M))
      ((gain • ∑ i, H i) ∘ (e.symm : X → M)) ((count:ℝ)*K) := by
  have sum (A : I → M → Y) :
      ((gain • ∑ i, A i) ∘ (e.symm : X → M)) =
        fun x => gain • ∑ i, (A i ∘ (e.symm : X → M)) x := by
    funext x
    simp only [Function.comp_apply,Pi.smul_apply,Finset.sum_apply]
  rw [sum F,sum H]
  apply active_slow_pair op kn count gain ok _ _ paid
  intro x hx
  exact ⟨_,few x hx,fun i missing => off i x hx (fun hit => missing
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩))⟩

#print axioms masked_slow_positions

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
