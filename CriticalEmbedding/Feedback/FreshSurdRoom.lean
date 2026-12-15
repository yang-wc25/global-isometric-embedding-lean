import CriticalEmbedding.Feedback.FreshSurdFamily
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint GlobalEmbedding.Upgrade SignedPencils.P04 NativeStress Stress Continuation
open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch01
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] {Fibre : Type}
  [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
open Module GlobalEmbedding.Upgrade SignedPencils.P04
open scoped Matrix.Norms.Elementwise
local notation "Model" => CriticalEmbedding.E n
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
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


private theorem fresh_surd_norm_sub {A : Type*} [NormedAddCommGroup A] (x y : A) (r : ℝ)
    (h : dist x y ≤ r) : ‖x-y‖ ≤ r := by rwa [dist_eq_norm] at h

/-- On the actual elected template the smoothed section still lies on
the same irrational branch at zero. Every matched stem in the half
tube, not just the original anchor, inherits a single phase floor. -/
theorem ReferenceOutputRoom.SamplingTemplate.fresh_surd_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) (s : ℕ) (R σ : ℝ) (rp : 0 < R) (sp : 0 < σ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z:Stem₁=>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let raw := fun k:T.centers=>
      freshCellRate tensor metric basis (T.source k.val) (T.cell k)
    ∃ h₀ > (0:ℝ), ∃ floor > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) h₀, ∀ u ∈ Icc (0:ℝ) (R*a^σ),
      ∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,dist w (nominal z.val) ≤ r₀/2 →
        ∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
          ∀ i ≤ 3*s+n, ∀ j ≤ 3*s+n,
            floor ≤ |((i:ℝ)+1)*raw k (u • θ,w) - ((j:ℝ)+1)| := by
  classical
  intro anchors nominal raw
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
  let family (k:T.centers) := (fun z:anchors=>nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ h₀ > (0:ℝ), ∃ floor > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) h₀, ∀ u ∈ Icc (0:ℝ) (R*a^σ),
        ∀ v ∈ family k,∀ w:Raw₁,dist w v ≤ r₀/2 →
        ∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
          ∀ i ≤ 3*s+n, ∀ j ≤ 3*s+n,
            floor ≤ |((i:ℝ)+1)*raw k (u • θ,w) - ((j:ℝ)+1)| := by
    let x:B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    have wf : ∀ v∈family k,∀ w:Raw₁,dist w v≤r₀ →
        (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
      rintro _ ⟨z,hz,rfl⟩ w hw
      have ds : dist w.1 z.val≤r₀ := (le_max_left _ _).trans hw
      have dc : ‖w.2.1-outputOrbitShape (room.shape packet) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val)≤r₀ from
            (le_max_left _ _).trans ((le_max_right _ _).trans hw))
      have dj : ‖w.2.2-outputOrbitJet (room.jet angular) z.val‖≤r₀ := by
        have hit : dist w.2.2 (outputOrbitJet (room.jet angular) z.val) ≤ r₀ :=
          (le_max_right _ _).trans ((le_max_right _ _).trans hw)
        exact fresh_surd_norm_sub w.2.2 (outputOrbitJet (room.jet angular) z.val) r₀ hit
      exact (test z hz w.1 ds w.2.1 dc w.2.2 dj
        (outputOrbitStress (room.shape packet) (room.stress packet stress T.null) z : Fibre)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    obtain ⟨h₀,hp,δ,dp,consume⟩ :=
      fresh_surd_template_family tensor metric basis (T.source k.val) (T.cell k)
        (body x _) (law x _) (nominal '' anchors) (family k) kb incl T.positive scale
        (compact x _) wf s R σ rp sp
    exact ⟨h₀,hp,δ,dp,fun a ha u hu v hv w hw θ hθ =>
      ((consume a ha u hu).2 v hv w hw θ hθ).2⟩
  choose h₀ hp δ dp pay using each
  obtain ⟨a₀,ap,small⟩ := positive_floor_on_finset h₀ hp Finset.univ
  obtain ⟨κ,kp,low⟩ := positive_floor_on_finset δ dp Finset.univ
  refine ⟨a₀,ap,κ,kp,?_⟩
  intro a ha u hu k z hz w hw θ hθ i hi j hj
  exact (low k (Finset.mem_univ k)).trans
    (pay k a ⟨ha.1,ha.2.trans (small k (Finset.mem_univ k))⟩ u hu _ ⟨z,hz,rfl⟩ w hw θ hθ i hi j hj)

#print axioms ReferenceOutputRoom.SamplingTemplate.fresh_surd_before_scale
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
