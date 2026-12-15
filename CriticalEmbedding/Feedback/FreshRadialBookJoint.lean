import CriticalEmbedding.Feedback.FreshRadialLiveCell

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing Endpoint.PrimaryGaussianTransport CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Metric GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.Elementwise
open Module CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

section BookJoint
variable {n h : ℕ} {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JRaw" => (A × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut)))
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (metric : Fibre ≃L[ℝ] (StrongDual ℝ Fibre))
  
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}
  (src : NativeCubicCenter r tensor metric (EuclideanSpace.basisFun (Fin n) ℝ).toBasis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))


local notation "Axes" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Pair" => Matrix (Fin n) (Fin 2) ℂ
local notation "Block" => ((Fin n → Fin n → ℂ) × (Fin n → Fin 2 → ℂ))
local notation "Mark" => (Matrix (Fin n) (Fin n) ℂ × StrongDual ℝ Model)
local notation "Laws" => NativeMarkSource r cell.d
local notation "Param" => (JRaw × Laws)
open FreshTable

local notation "Anchor" => ((Fibre →L[ℝ] JOut) × StrongDual ℝ Model)
local notation "Back" => (JOut →L[ℝ] Fibre)

/-- The early room encloses every eligible center in the half-tube.
Only the drift from the actual center, not its distance from the
nominal row, is required to shrink with the order. -/
def FreshRadialBook (L₀ : Set Laws) (μ : Measure Laws)
    (V : Set JRaw) (cap M₀ : ℝ) (s : ℕ) : Prop :=
  let ξ := freshCellFrequency tensor metric Axes src cell
  ∃ B : Set JRaw, IsCompact B ∧
    (∀ w ∈ B, cell.works tensor metric Axes src μ L₀ w) ∧
    (∀ v ∈ V, ∀ w, dist w v ≤ cap/2 → w ∈ B) ∧
  ∃ I : Set Anchor, IsCompact I ∧
    (∀ p ∈ I, finrank ℝ p.1.ker=n ∧ finrank ℝ (mixedStressPencil tensor p.1 p.2).ker=2) ∧
  ∃ t > (0:ℝ), t ≤ cap ∧
  ∃ K₀ : Set Param, IsCompact K₀ ∧ K₀ ⊆ cell.guard ∧
    (∀ w∈B,∀ u∈Icc (0:ℝ) t,∀ θ∈L₀, freshRadialPlace cell w (u • θ) ∈ K₀) ∧
  ∃ marks : Set Mark, IsCompact marks ∧
    (∀ y ∈ marks, y.1.transpose = y.1) ∧
    (∀ y ∈ marks, (phaseImaginaryWeight y.1).PosDef) ∧
  ∃ mat : Set Block, IsCompact mat ∧ (∀ y∈mat, PoleSafe s (Matrix.of y.2)) ∧
  ∃ fee ≥ (0:ℝ),
    (∀ p∈K₀, freshRadialMark tensor metric src cell p ∈ marks ∧
      (fun i l => whitenedHessian (cell.hessian p) i l,
       fun i l => freshRadialColumns tensor metric src cell p i l) ∈ mat ∧
      (∀ a, ‖cell.left p a‖ ≤ fee) ∧ ‖nativeRightColumn (cell.right p)‖ ≤ fee) ∧
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ t ∧ δ ≤ cap/4 ∧
      ∀ v ∈ V, ∀ w z, dist w v ≤ cap/3 → dist z w ≤ δ →
      ∀ R : Back, ‖R‖ ≤ M₀ → w.2.1.comp R = ContinuousLinearMap.id ℝ JOut →
        z ∈ B ∧ (w.2.1, ξ w 0) ∈ I ∧
        ∀ u ∈ Icc (0:ℝ) δ, ∀ θ ∈ L₀,
          freshRadialPlace cell z (u • θ) ∈ K₀ ∧ ‖ξ z (u • θ) - ξ w 0‖ < ε

theorem freshRadial_book_joint
    (L₀ : Set Laws) (μ : Measure Laws)
    (W V : Set JRaw) (cw : IsCompact W)
    (inside : V ⊆ W) {cap : ℝ} (cp : 0 < cap) (scale : cap ≤ cell.scale)
    (cl : IsCompact L₀) (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (paid : ∀ v ∈ V, ∀ w : JRaw, dist w v ≤ cap →
      cell.works tensor metric Axes src μ L₀ w)
    (dim : finrank ℝ Fibre=h+n) (M₀ : ℝ) (s : ℕ) :
    FreshRadialBook tensor metric src cell L₀ μ V cap M₀ s := by
  letI : ProperSpace JRaw := FiniteDimensional.proper ℝ JRaw
  let B := cthickening (3*cap/4) V
  let D₁ := cthickening (cap/3) V
  have cb : IsCompact B :=
    isCompact_of_isClosed_isBounded isClosed_cthickening (cw.isBounded.subset inside).cthickening
  have cd : IsCompact D₁ :=
    isCompact_of_isClosed_isBounded isClosed_cthickening (cw.isBounded.subset inside).cthickening
  have work : ∀ w ∈ B, cell.works tensor metric Axes src μ L₀ w := by
    intro w hw
    have closeAt : w ∈ thickening cap V := cthickening_subset_thickening' cp (by linarith only [cp]) V hw
    obtain ⟨v,hv,hit⟩ := mem_thickening_iff.mp closeAt
    exact paid v hv w hit.le
  have localWork : ∀ w ∈ D₁, ∀ z : JRaw, dist z w ≤ cap/2 →
      cell.works tensor metric Axes src μ L₀ z := by
    intro w hw z hz
    have closeAt : w ∈ thickening (cap/2) V :=
      cthickening_subset_thickening' (half_pos cp) (by linarith only [cp]) V hw
    obtain ⟨v,hv,hit⟩ := mem_thickening_iff.mp closeAt
    exact paid v hv z ((dist_triangle z w v).trans (by linarith only [hz,hit]))
  obtain ⟨I,ci,rank,shift⟩ := fresh_surd_anchor tensor metric Axes src cell L₀ μ D₁ D₁ cd
    (Subset.refl _) (half_pos cp) ((half_lt_self cp).le.trans scale) cl og rg localWork dim M₀
  obtain ⟨t,tp,tc,K₀,ck,sub,live,marks,cm,symm,pos,mat,cmat,ok,fee,fn,pay⟩ :=
    freshRadial_native_book tensor metric src cell L₀ μ B cb work cap cp scale cl rg s
  have core (v) (hv:v∈V) (w) (hw:dist w v ≤ 3*cap/4) : w∈B :=
    mem_cthickening_of_dist_le w v (3*cap/4) V hv hw
  refine ⟨B,cb,work,(fun v hv w hw => core v hv w (by linarith only [hw,cp])),I,ci,rank,t,tp,tc,K₀,ck,sub,live,marks,cm,symm,pos,mat,cmat,ok,
    fee,fn,pay,?_⟩
  intro ε ep
  obtain ⟨u,up,small,joint⟩ := shift ε ep
  have uq : u ≤ cap/4 := by linarith only [small]
  refine ⟨min u t,lt_min up tp,min_le_right _ _,(min_le_left _ _).trans uq,?_⟩
  intro v hv w z closeAt step R cost section₀
  have hstep := step.trans (min_le_left _ _)
  -- A frozen stem may be cap/3 from the chosen live address. Add at most
  -- cap/4 of motion: 7cap/12, still strictly inside the 3cap/4 book.
  have reserve : cap/3+cap/4 = 7*cap/12 := by ring
  have room : 7*cap/12 < 3*cap/4 := by linarith only [cp]
  have hz := core v hv z ((dist_triangle z w v).trans
    (by linarith only [reserve,room,closeAt,hstep,uq]))
  have hw : w ∈ D₁ := mem_cthickening_of_dist_le w v (cap/3) V hv closeAt
  obtain ⟨init,move⟩ := joint w hw w z (by simpa using up.le) hstep R cost section₀
  refine ⟨hz,init,?_⟩
  intro a ha θ hθ
  exact ⟨live z hz a ⟨ha.1,ha.2.trans (min_le_right _ _)⟩ θ hθ,
    move a ⟨ha.1,ha.2.trans (min_le_left _ _)⟩ θ hθ⟩

end BookJoint

section Template
open NativeStress Stress Continuation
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


private theorem freshRadial_norm_sub {A : Type*} [NormedAddCommGroup A] (x y : A) (r : ℝ)
    (h : dist x y ≤ r) : ‖x-y‖ ≤ r := by rwa [dist_eq_norm] at h


/-- The admissible nominal family uses every point in the window.
The later matched address chooses a witness in this family, not a
new physical room or a new compact set. -/
theorem ReferenceOutputRoom.SamplingTemplate.fresh_radial_books
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric (EuclideanSpace.basisFun (Fin n) ℝ).toBasis packet angular stress sign law body r₀)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) (dim : finrank ℝ Fibre=h+n) (M₀ : ℝ) (s : ℕ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z:Stem₁=>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    ∀ k:T.centers,
      let x:B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      FreshRadialBook tensor metric (T.source k.val) (T.cell k) (body x _) (law x _)
        ((fun z:anchors => nominal z.val) '' T.window k) r₀ M₀ s := by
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
  let family (k:T.centers) := (fun z:anchors=>nominal z.val) '' T.window k
  intro k
  let x:B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
  obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
  have incl : family k⊆nominal '' anchors := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have wf : ∀ v∈family k,∀ w:Raw₁,dist w v≤r₀ →
      (T.cell k).works tensor metric (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (T.source k.val) (law x _) (body x _) w := by
    rintro _ ⟨z,hz,rfl⟩ w hw
    have ds : dist w.1 z.val≤r₀ := (le_max_left _ _).trans hw
    have dc : ‖w.2.1-outputOrbitShape (room.shape packet) z.val‖≤r₀ := by
      simpa only [dist_eq_norm] using
        (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val)≤r₀ from
          (le_max_left _ _).trans ((le_max_right _ _).trans hw))
    have dj : ‖w.2.2-outputOrbitJet (room.jet angular) z.val‖≤r₀ := by
      have hit : dist w.2.2 (outputOrbitJet (room.jet angular) z.val) ≤ r₀ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hw)
      exact freshRadial_norm_sub w.2.2 (outputOrbitJet (room.jet angular) z.val) r₀ hit
    exact (test z hz w.1 ds w.2.1 dc w.2.2 dj
      (outputOrbitStress (room.shape packet) (room.stress packet stress T.null) z : Fibre)
      (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  exact freshRadial_book_joint tensor metric (T.source k.val) (T.cell k)
    (body x _) (law x _) (nominal '' anchors) (family k) kb incl T.positive scale
    (compact x _) og rg wf dim M₀ s

end Template
#print axioms freshRadial_book_joint
#print axioms ReferenceOutputRoom.SamplingTemplate.fresh_radial_books
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
