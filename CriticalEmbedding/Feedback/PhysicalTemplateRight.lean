import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Feedback.PhysicalRightReserve

/-! A single pre-election right-column price for every chart and
every angular scale of the registered finite sampling template. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module Filter Topology GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 GlobalEmbedding.Upgrade NewBatch01 NewBatch06
open scoped Classical ContDiff BigOperators TensorProduct InnerProductSpace Matrix.Norms.Elementwise
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev retainedMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev retainedMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev retainedMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] retainedMapNorm retainedMapSeminorm retainedMapSpace

private abbrev retainedMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev retainedMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := retainedMapNorm A B
  infer_instance

attribute [local instance 2300] retainedMapOpNorm retainedMapTopology

variable {n h : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "Model" => CriticalEmbedding.E n
open MeasureTheory Metric SignedPencils.P04
variable {A₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
  {ambient paid : ℕ} {embed : M→CriticalEmbedding.E ambient}
  {B₁ : Set A₁} {material : A₁→M}
  {names₁ : Fin h ≃ Fin paid ⊕ (Unit ⊕ Fin (ambient-n))}
  {room : ReferenceOutputRoom embed B₁ material names₁}
local notation "Out₁" => CriticalEmbedding.E h
local notation "Full₁" => (CriticalEmbedding.E (paid+1) × CriticalEmbedding.E ambient)
local notation "Stem₁" => (A₁ × (Out₁ →L[ℝ] Out₁))
local notation "Raw₁" => (Stem₁ × ((Fibre →L[ℝ] Out₁) × (Model →L[ℝ] Fibre →L[ℝ] Out₁)))

/-- Keep the same original source and box. A possibly nonclosed
window is charged via its image in the compact set of all anchors. -/
theorem ReferenceOutputRoom.SamplingTemplate.registered_right_price
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    ∃ B > (0:ℝ), ∀ k : T.centers, ∀ z : anchors, z ∈ T.window k →
      ∀ w : Raw₁, dist w (nominal z.val) ≤ r₀/2 →
      ∀ a ∈ Icc (0:ℝ) r₀, ∀ θ ∈ body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
      let c := T.cell k
      let p := (w,c.sectionPoint w + a • θ)
      let ξ := (T.source k.val).chart (1,c.angle p)
      p ∈ c.guard ∧ ξ ≠ 0 ∧ (∀ l, ‖c.right p l‖ ≤ B) ∧
      NativePhysicalSampleAt tensor metric basis w.2.1 w.2.2 ξ (c.right p) (c.left p) (c.hessian p) := by
  classical
  intro anchors nominal
  have ck : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u:Stem₁) (hu:u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  let family (k : T.centers) := (fun z : anchors => nominal z.val) '' T.window k
  have closures (k : T.centers) : IsCompact (closure (family k)) := by
    apply kb.of_isClosed_subset isClosed_closure
    apply closure_minimal _ kb.isClosed
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have active (k : T.centers) (v : Raw₁) (hv : v ∈ family k) (w : Raw₁) (nearby : dist w v ≤ r₀) :
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
    obtain ⟨z,hz,rfl⟩ := hv
    have stem : dist w.1 z.val ≤ r₀ := (le_max_left _ _).trans nearby
    have row : ‖w.2.1 - outputOrbitShape (room.shape packet) z‖ ≤ r₀ := by
      rw [← dist_eq_norm]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans nearby
    have jet : ‖w.2.2 - outputOrbitJet (room.jet angular) z‖ ≤ r₀ := by
      letI : NormedAddCommGroup (Fibre →L[ℝ] Out₁) := retainedMapNorm Fibre Out₁
      letI : NormedSpace ℝ (Fibre →L[ℝ] Out₁) := retainedMapSpace Fibre Out₁
      letI : SeminormedAddCommGroup (Model →L[ℝ] Fibre →L[ℝ] Out₁) :=
        retainedMapSeminorm Model (Fibre →L[ℝ] Out₁)
      rw [← dist_eq_norm]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans nearby
    exact (T.haar_box k z hz w.1 stem w.2.1 row w.2.2 jet (stress z.val.1)
      (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  have each (k : T.centers) := (T.cell k).prepaid_native_right tensor metric basis
    (T.source k.val) (closures k) (compact ⟨k.val.val.1,room.subset k.val.property.1⟩ _)
    (T.paid k).2.2.2.2.2.1 T.positive (T.paid k).2.2.1 (active k)
  choose B pos quote using each
  refine ⟨1 + ∑ k, B k,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun k _ => (pos k).le),?_⟩
  intro k z hz w nearby a ha θ hθ c p ξ
  obtain ⟨inside,nz,bound,sample⟩ := quote k _ ⟨z,hz,rfl⟩ w nearby a ha θ hθ
  have fee := Finset.single_le_sum (f:=B) (fun l _ => (pos l).le) (Finset.mem_univ k)
  exact ⟨inside,nz,fun l => (bound l).trans (fee.trans (le_add_of_nonneg_left zero_le_one)),sample⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_right_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
