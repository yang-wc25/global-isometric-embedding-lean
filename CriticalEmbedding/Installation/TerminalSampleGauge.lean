import CriticalEmbedding.Coefficients.NativeCompactStressMarks
import CriticalEmbedding.Foundations.Phase1.CovectorReading
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling

/-!
# Physical sampling under changes of output coordinates

The same marked cell is read on the physical jet. The kernel argument uses
a local change of outputs and a compact unit energy shell.
-/

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CriticalEmbedding.Installation.TerminalSampledShape
section NativeGauge
open Set Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04
open scoped Topology ContDiff InnerProductSpace ComplexOrder Matrix.Norms.Elementwise

section SampleGauge

variable {V : Type*} {S : Type*} {N : Type*} {«ι» : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [Fintype «ι»] [DecidableEq «ι»]

/-- An output change preserves the physical sample when the derivative
agrees on the true kernel of the same row. -/
private theorem native_sample_output_change
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v:S, v≠0 → 0<g v v) (e : Basis «ι» ℝ V)
    (C C' : S →L[ℝ] N) («D» «D'» : V →L[ℝ] S →L[ℝ] N)
    (L : N ≃L[ℝ] N) (onto : Function.Surjective C) (rows : ∀ v, C' v=L (C v))
    (kerJet : ∀ t v, v∈C.ker → «D'» t v=L («D» t v))
    (ξ : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H : Matrix «ι» «ι» ℂ)
    (h : NativePhysicalSampleAt j g e C «D» ξ b Q H) :
    nativePhysicalPair j g e C' «D'» ξ b Q = nativePhysicalPair j g e C «D» ξ b Q ∧
      nativePhysicalRatio j g e C' «D'» ξ b Q H = nativePhysicalRatio j g e C «D» ξ b Q H ∧
      NativePhysicalSampleAt j g e C' «D'» ξ b Q H := by
  have onto' : Function.Surjective C' := by
    intro w
    obtain ⟨v,rfl⟩ := L.surjective w
    obtain ⟨q,rfl⟩ := onto v
    exact ⟨q,rows q⟩
  have kerEq (v : S) : v∈C'.ker ↔ v∈C.ker := by
    change C' v=0 ↔ C v=0
    rw [rows v]
    constructor
    · intro hv
      apply L.injective
      simpa only [map_zero] using hv
    · intro hv
      rw [hv,map_zero]
  have ri (w : N) : metricRowRightInverse g C' (L w)=metricRowRightInverse g C w := by
    obtain ⟨v,rfl⟩ := onto w
    have hp := metricKernelProjection_change g g positive positive C C' onto onto'
      (ContinuousLinearEquiv.refl ℝ S) L (fun _ _ => rfl) rows v
    change v-metricRowRightInverse g C (C v) = v-metricRowRightInverse g C' (C' v) at hp
    rw [rows v] at hp
    simpa only [sub_sub_cancel] using (congrArg (fun a:S => v-a) hp).symm
  have tbl (k : Fin 2) : fullShapeJetTable j g e (C',«D'») ξ (b k) Q =
      fullShapeJetTable j g e (C,«D») ξ (b k) Q := by
    apply Prod.ext
    · rfl
    · funext i a
      change mixedStressCovector j ξ (b k) (metricRowRightInverse g C' («D'» (e i) (Q a))) =
        mixedStressCovector j ξ (b k) (metricRowRightInverse g C («D» (e i) (Q a)))
      rw [kerJet (e i) (Q a) (h.2.1 a).1,ri]
  have pair : nativePhysicalPair j g e C' «D'» ξ b Q = nativePhysicalPair j g e C «D» ξ b Q :=
    congrArg (fun t : Fin 2 → Matrix «ι» (Fin 2) ℝ × Matrix «ι» (Fin 2) ℝ =>
      (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))) (funext tbl)
  refine ⟨pair,rfl,?_⟩
  unfold NativePhysicalSampleAt
  rw [pair]
  refine ⟨?_,fun k => ⟨(kerEq _).mpr (h.2.1 k).1,(h.2.1 k).2⟩,h.2.2⟩
  intro k
  apply (mem_mixedStressPencil_ker_iff j C' ξ (b k)).mpr
  intro v hv
  exact ((mem_mixedStressPencil_ker_iff j C ξ (b k)).mp (h.1 k)) v ((kerEq v).mp hv)

/-- A genuine kernel covector has the same physical reading in either
positive auxiliary metric, on the same surjective row and full jet. -/
private theorem native_sample_from_cell_in_chart_metric
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g₀ g₁ : S ≃L[ℝ] StrongDual ℝ S)
    (pos₀ : ∀ v:S, v≠0 → 0<g₀ v v) (pos₁ : ∀ v:S, v≠0 → 0<g₁ v v)
    (e : Basis «ι» ℝ V) (C : S →L[ℝ] N) («D» : V →L[ℝ] S →L[ℝ] N)
    (sur : Function.Surjective C) (ξ : StrongDual ℝ V)
    (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H : Matrix «ι» «ι» ℂ)
    (sample : NativePhysicalSampleAt j g₀ e C «D» ξ b Q H) :
    NativePhysicalSampleAt j g₁ e C «D» ξ b Q H := by
  have table (k : Fin 2) : fullShapeJetTable j g₁ e (C,«D») ξ (b k) Q=fullShapeJetTable j g₀ e (C,«D») ξ (b k) Q := by
    have eq := metricRowCoefficient_independent g₁ g₀ pos₁ pos₀ C sur
      (mixedStressCovector j ξ (b k)) ((mem_mixedStressPencil_ker_iff j C ξ (b k)).mp (sample.1 k))
    unfold fullShapeJetTable fullShapeJetTableFor
    rw [eq]
  have tables : nativePhysicalPair j g₁ e C «D» ξ b Q = nativePhysicalPair j g₀ e C «D» ξ b Q :=
    congrArg (fun T : Fin 2 → Matrix «ι» (Fin 2) ℝ × Matrix «ι» (Fin 2) ℝ =>
      (openedRightTable (fun k => (T k).1),openedRightTable (fun k => (T k).2))) (funext table)
  unfold NativePhysicalSampleAt
  rw [tables]
  exact sample

/-- Pull back the purchased cell along the current material and full shape jet.
Its guard, continued point and entire original sampling estimate are retained. -/
private theorem native_purchased_cell_on_current_jet
    {X : Type*} [TopologicalSpace X] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : Type*} {B : Type*} {κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Fintype κ] [DecidableEq κ] {r : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g₀ : S ≃L[ℝ] StrongDual ℝ S)
    (pos₀ : ∀ v:S, v≠0 → 0<g₀ v v) (e : Basis «ι» ℝ V)
    {C₀ : S →L[ℝ] N} {D₀ : V →L[ℝ] S →L[ℝ] N}
    (s : NativeCubicCenter r j g₀ e C₀ D₀ P B κ)
    (c : NativeMarkedCell r A P V S N «ι») (opened : IsOpen c.guard)
    (μ : MeasureTheory.Measure (NativeMarkSource r c.d)) (K : Set (NativeMarkSource r c.d))
    (O : Set X) (op : IsOpen O) (x : X) (hx : x∈O)
    (raw : X → A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) (cont : ContinuousOn raw O)
    (g : X → S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ y∈O, ∀ v:S, v≠0 → 0<g y v v)
    (onto : ∀ y∈O, Function.Surjective (raw y).2.1)
    (paid : c.works j g₀ e s μ K (raw x)) :
    let inc := fun t : X × NativeMarkSource r c.d => (raw t.1,t.2)
    let guard := (Prod.fst ⁻¹' O) ∩ (inc ⁻¹' c.guard)
    let ξ := fun t => s.chart (1,c.angle (inc t))
    let rate := fun t : X × NativeMarkSource r c.d => nativePhysicalRatio j (g t.1) e (raw t.1).2.1 (raw t.1).2.2
      (ξ t) (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t))
    IsOpen guard ∧ (x,c.sectionPoint (raw x))∈guard ∧
      (∀ t∈guard, NativePhysicalSampleAt j (g t.1) e (raw t.1).2.1 (raw t.1).2.2
        (ξ t) (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t))) ∧
      NativeFiberSampling μ rate x (c.sectionPoint (raw x)) guard K c.scale c.constant c.cutoff := by
  intro inc guard ξ rate
  have samples := paid.2.2.2.2.2.2.2.2.2.2.2.1
  have fee := paid.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_,⟨hx,paid.1⟩,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have on : ContinuousAt inc t :=
      ((cont.continuousAt (op.mem_nhds ht.1)).comp continuousAt_fst).prodMk continuousAt_snd
    exact inter_mem ((op.preimage continuous_fst).mem_nhds ht.1) (on (opened.mem_nhds ht.2))
  · intro t ht
    exact native_sample_from_cell_in_chart_metric j g₀ (g t.1) pos₀ (pos t.1 ht.1) e
      (raw t.1).2.1 (raw t.1).2.2 (onto t.1 ht.1) (ξ t)
      (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t)) (samples (inc t) ht.2).1
  · intro a ha hcap
    obtain ⟨maps,bill⟩ := fee a ha hcap
    exact ⟨fun θ hθ => ⟨hx,maps hθ⟩,bill⟩

#print axioms native_sample_from_cell_in_chart_metric
#print axioms native_purchased_cell_on_current_jet

private theorem native_fiber_sampling_change_output
    {X Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g : X → S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V)
    (paid actual : X → S →L[ℝ] N) (dPaid dActual : X → V →L[ℝ] S →L[ℝ] N)
    (ξ : X×Z → StrongDual ℝ V) (b : X×Z → Fin 2 → StrongDual ℝ V)
    (Q : X×Z → Fin 2 → S) (H : X×Z → Matrix «ι» «ι» ℂ)
    (μ : MeasureTheory.Measure Z) (K : Set Z) (G : Set (X×Z))
    (x : X) (o : Z) (scale fee : ℝ) (cutoff : ℕ)
    (changeAt : ∀ t∈G, (∀ v:S,v≠0 → 0<g t.1 v v) ∧ Function.Surjective (paid t.1) ∧
      ∃ U:N ≃L[ℝ] N, (∀ v,actual t.1 v=U (paid t.1 v)) ∧
        ∀ h v,v∈(paid t.1).ker → dActual t.1 h v=U (dPaid t.1 h v))
    (samples : ∀ t∈G,NativePhysicalSampleAt j (g t.1) e (paid t.1) (dPaid t.1)
      (ξ t) (b t) (Q t) (H t))
    (bought : NativeFiberSampling μ (fun t => nativePhysicalRatio j (g t.1) e (paid t.1)
      (dPaid t.1) (ξ t) (b t) (Q t) (H t)) x o G K scale fee cutoff) :
    (∀ t∈G,nativePhysicalPair j (g t.1) e (actual t.1) (dActual t.1) (ξ t) (b t) (Q t) =
        nativePhysicalPair j (g t.1) e (paid t.1) (dPaid t.1) (ξ t) (b t) (Q t) ∧
      NativePhysicalSampleAt j (g t.1) e (actual t.1) (dActual t.1)
        (ξ t) (b t) (Q t) (H t)) ∧
    NativeFiberSampling μ (fun t => nativePhysicalRatio j (g t.1) e (actual t.1)
      (dActual t.1) (ξ t) (b t) (Q t) (H t)) x o G K scale fee cutoff := by
  have rateEq :
      (fun t : X×Z => nativePhysicalRatio j (g t.1) e (actual t.1) (dActual t.1)
        (ξ t) (b t) (Q t) (H t)) =
      (fun t : X×Z => nativePhysicalRatio j (g t.1) e (paid t.1) (dPaid t.1)
        (ξ t) (b t) (Q t) (H t)) := rfl
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨pos,onto,U,rows,jets⟩ := changeAt t ht
    have same := native_sample_output_change j (g t.1) pos e (paid t.1) (actual t.1)
      (dPaid t.1) (dActual t.1) U onto rows jets (ξ t) (b t) (Q t) (H t) (samples t ht)
    exact ⟨same.1,same.2.2⟩
  · rw [rateEq]
    exact bought

#print axioms native_fiber_sampling_change_output


/-- The same purchased fiber law and full physical pair on the actual row. -/
theorem native_purchased_cell_on_physical_jet
    {X : Type*} [TopologicalSpace X] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : Type*} {B : Type*} {κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Fintype κ] [DecidableEq κ] {r : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (g₀ : S ≃L[ℝ] StrongDual ℝ S)
    (pos₀ : ∀ v:S, v≠0 → 0<g₀ v v) (e : Basis «ι» ℝ V)
    {C₀ : S →L[ℝ] N} {D₀ : V →L[ℝ] S →L[ℝ] N}
    (s : NativeCubicCenter r j g₀ e C₀ D₀ P B κ)
    (c : NativeMarkedCell r A P V S N «ι») (opened : IsOpen c.guard)
    (μ : MeasureTheory.Measure (NativeMarkSource r c.d)) (K : Set (NativeMarkSource r c.d))
    (O : Set X) (op : IsOpen O) (x : X) (hx : x∈O)
    (raw : X → A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) (cont : ContinuousOn raw O)
    (g : X → S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ y∈O, ∀ v:S, v≠0 → 0<g y v v)
    (onto : ∀ y∈O, Function.Surjective (raw y).2.1)
    (paid : c.works j g₀ e s μ K (raw x))
    (actual : X → S→L[ℝ]N) (dActual : X → V→L[ℝ]S→L[ℝ]N)
    (undo : ∀ y∈O,∃ U : N ≃L[ℝ] N,
      (∀ σ,actual y σ=U ((raw y).2.1 σ)) ∧
      ∀ d σ,σ∈(raw y).2.1.ker → dActual y d σ=U ((raw y).2.2 d σ)) :
    let inc := fun t : X × NativeMarkSource r c.d => (raw t.1,t.2)
    let guard := (Prod.fst ⁻¹' O) ∩ (inc ⁻¹' c.guard)
    let ξ := fun t => s.chart (1,c.angle (inc t))
    let right := fun t => c.right (inc t)
    let left := fun t => c.left (inc t)
    let hess := fun t => c.hessian (inc t)
    IsOpen guard ∧ (x,c.sectionPoint (raw x))∈guard ∧
      (∀ t∈guard,nativePhysicalPair j (g t.1) e (actual t.1) (dActual t.1)
          (ξ t) (right t) (left t) =
        nativePhysicalPair j (g t.1) e (raw t.1).2.1 (raw t.1).2.2
          (ξ t) (right t) (left t) ∧
        NativePhysicalSampleAt j (g t.1) e (actual t.1) (dActual t.1)
          (ξ t) (right t) (left t) (hess t)) ∧
      NativeFiberSampling μ
        (fun t => nativePhysicalRatio j (g t.1) e (actual t.1) (dActual t.1)
          (ξ t) (right t) (left t) (hess t))
        x (c.sectionPoint (raw x)) guard K c.scale c.constant c.cutoff := by
  intro inc guard ξ right left hess
  obtain ⟨openGuard,hit,samples,fee⟩ := native_purchased_cell_on_current_jet
    j g₀ pos₀ e s c opened μ K O op x hx raw cont g pos onto paid
  have actualSamples := native_fiber_sampling_change_output
    j g e (fun y => (raw y).2.1) actual (fun y => (raw y).2.2) dActual
    ξ right left hess μ K guard x (c.sectionPoint (raw x)) c.scale c.constant c.cutoff
    (fun t ht => ⟨pos t.1 ht.1,onto t.1 ht.1,undo t.1 ht.1⟩) samples fee
  exact ⟨openGuard,hit,actualSamples.1,actualSamples.2⟩

#print axioms native_purchased_cell_on_physical_jet



end SampleGauge

variable {V : Type*} {S : Type*} {N : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- The metric row right inverse is smooth for finite normed coordinates. -/
private theorem native_metric_row_right_inverse_smooth
    (g : S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ v:S,v≠0 → 0<g v v)
    (C : S →L[ℝ] N) (onto : Function.Surjective C) :
    ContDiffAt ℝ ∞ (metricRowRightInverse g) C := by
  have hT : ContDiff ℝ ∞ (fun B : S →L[ℝ] N => metricRowTranspose B) := by
    apply contDiff_clm_apply_iff.mpr
    intro ℓ
    exact (contDiff_const (c:=ℓ)).clm_comp contDiff_id
  have hGm : ContDiff ℝ ∞ (metricRowGram g (W:=N)) :=
    contDiff_id.clm_comp (contDiff_const.clm_comp hT)
  have hi := (metricRowGram_isInvertible g pos C onto).contDiffAt_map_inverse.comp C hGm.contDiffAt
  exact contDiffAt_const.clm_comp (hT.contDiffAt.clm_comp hi)

/-- The derivative of an output field contributes zero on the row kernel. -/
theorem native_kernel_jet_of_output_germ
    (C G : V → S →L[ℝ] N) (L : V → N →L[ℝ] N) (x : V)
    (hC : DifferentiableAt ℝ C x) (hL : DifferentiableAt ℝ L x)
    (align : G =ᶠ[𝓝 x] fun y => (L y).comp (C y)) :
    ∀ t v, v∈(C x).ker → fderiv ℝ G x t v=L x (fderiv ℝ C x t v) := by
  have hd := (hL.hasFDerivAt.clm_comp hC.hasFDerivAt).congr_of_eventuallyEq align
  intro t v hv
  have formula : fderiv ℝ G x t v = L x (fderiv ℝ C x t v) + fderiv ℝ L x t (C x v) :=
    congrArg (fun T : V→L[ℝ] S→L[ℝ] N => T t v) hd.fderiv
  have z : C x v=0 := hv
  simpa only [z,map_zero,add_zero] using formula

/-- Smooth row fields determine a smooth output action from their pointwise
local output equivalences; no smooth choice of those equivalences is needed. -/
theorem native_kernel_jet_of_local_output_maps
    (g : S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ v:S, v≠0 → 0<g v v)
    (C G : V→S→L[ℝ] N) (x : V) (hC : DifferentiableAt ℝ C x)
    (hG : DifferentiableAt ℝ G x) (onto : Function.Surjective (C x))
    (maps : ∀ᶠ y in 𝓝 x, ∃ U : N ≃L[ℝ] N, ∀ v, G y v=U (C y v)) :
    ∃ U : N ≃L[ℝ] N, (∀ v,G x v=U (C x v)) ∧
      ∀ t v, v∈(C x).ker → fderiv ℝ G x t v=U (fderiv ℝ C x t v) := by
  let R := fun y => metricRowRightInverse g (C y)
  let A := fun y => (G y).comp (R y)
  have smoothR := native_metric_row_right_inverse_smooth g pos (C x) onto
  have dR : DifferentiableAt ℝ R x := (smoothR.differentiableAt (by simp)).comp x hC
  have dA : DifferentiableAt ℝ A x := (hG.hasFDerivAt.clm_comp dR.hasFDerivAt).differentiableAt
  have on : ∀ᶠ y in 𝓝 x, Function.Surjective (C y) :=
    hC.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have agree : G =ᶠ[𝓝 x] fun y => (A y).comp (C y) := by
    filter_upwards [on,maps] with y hy m
    obtain ⟨U,read⟩ := m
    have right : Function.RightInverse (R y) (C y) := metricRowRightInverse_rightInverse g pos (C y) hy
    apply ContinuousLinearMap.ext
    intro v
    change G y v = G y (R y (C y v))
    rw [read v,read (R y (C y v)),right (C y v)]
  obtain ⟨U,read⟩ := maps.self_of_nhds
  have right : Function.RightInverse (R x) (C x) := metricRowRightInverse_rightInverse g pos (C x) onto
  have atx (w:N) : A x w=U w := by
    change G x (R x w)=U w
    rw [read (R x w),right w]
  refine ⟨U,read,?_⟩
  intro t v hv
  exact (native_kernel_jet_of_output_germ C G A x hC dA agree t v hv).trans (atx _)

/-- Use the derivative of the actual changed row field, including the
derivative of its output change, in the original full jet test. -/
theorem native_changed_row_test_jet
    (model gathered current : V → S →L[ℝ] N) (change : V → N →L[ℝ] N) (x : V)
    (fast : V →L[ℝ] S →L[ℝ] N) (η fee : ℝ)
    (dm : DifferentiableAt ℝ model x) (dc : DifferentiableAt ℝ current x)
    (du : DifferentiableAt ℝ change x) (unit : ‖change x‖ ≤ 1)
    (duOne : ‖fderiv ℝ change x‖ ≤ 1)
    (same : gathered =ᶠ[𝓝 x] fun z => (change z).comp (model z))
    (gap : Dist.dist (current x,fderiv ℝ current x) (model x,fderiv ℝ model x) < 2*η)
    (frozen : ‖fderiv ℝ gathered x-fast‖ ≤ fee) :
    let test := fun z : V => (change z).comp (current z)
    DifferentiableAt ℝ test x ∧
      Dist.dist (test x,fderiv ℝ test x) (gathered x,fast) < 4*η+fee ∧
      ∀ t σ, σ∈(current x).ker → fderiv ℝ test x t σ=change x (fderiv ℝ current x t σ) := by
  intro test
  let d0 := current x-model x
  let d1 := fderiv ℝ current x-fderiv ℝ model x
  have hTest := du.hasFDerivAt.clm_comp dc.hasFDerivAt
  have hGather := (du.hasFDerivAt.clm_comp dm.hasFDerivAt).congr_of_eventuallyEq same
  have ct (A : S→L[ℝ]N) : ‖(change x).comp A‖ ≤ ‖A‖ :=
    ((change x).opNorm_comp_le A).trans
      ((mul_le_mul_of_nonneg_right unit (norm_nonneg A)).trans_eq (one_mul _))
  have valueEq : test x-gathered x=(change x).comp d0 := by
    rw [same.self_of_nhds]
    apply ContinuousLinearMap.ext
    intro σ
    exact (map_sub (change x) (current x σ) (model x σ)).symm
  have valueLe : ‖test x-gathered x‖ ≤ ‖d0‖ := by
    rw [valueEq]
    exact ct d0
  have dirEq (t : V) : (fderiv ℝ test x-fderiv ℝ gathered x) t =
      (change x).comp (d1 t)+(fderiv ℝ change x t).comp d0 := by
    apply ContinuousLinearMap.ext
    intro σ
    have ht := congrArg (fun R : V→L[ℝ] S→L[ℝ]N => R t σ) hTest.fderiv
    have hg := congrArg (fun R : V→L[ℝ] S→L[ℝ]N => R t σ) hGather.fderiv
    change fderiv ℝ test x t σ-fderiv ℝ gathered x t σ = _
    rw [show fderiv ℝ test x t σ=change x (fderiv ℝ current x t σ)+fderiv ℝ change x t (current x σ) from ht,
      show fderiv ℝ gathered x t σ=change x (fderiv ℝ model x t σ)+fderiv ℝ change x t (model x σ) from hg]
    simp only [d0,d1,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  have derivLe : ‖fderiv ℝ test x-fderiv ℝ gathered x‖ ≤ ‖d1‖+‖d0‖ := by
    refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ test x-fderiv ℝ gathered x) (add_nonneg (norm_nonneg d1) (norm_nonneg d0)) ?_
    intro t
    rw [dirEq]
    have dUnit : ‖fderiv ℝ change x t‖ ≤ ‖t‖ :=
      ((fderiv ℝ change x).le_opNorm t).trans
        ((mul_le_mul_of_nonneg_right duOne (norm_nonneg t)).trans_eq (one_mul _))
    calc
      _ ≤ ‖(change x).comp (d1 t)‖+‖(fderiv ℝ change x t).comp d0‖ := norm_add_le _ _
      _ ≤ ‖d1 t‖+‖t‖*‖d0‖ := add_le_add (ct _) (((fderiv ℝ change x t).opNorm_comp_le d0).trans
        (mul_le_mul_of_nonneg_right dUnit (norm_nonneg d0)))
      _ ≤ ‖d1‖*‖t‖+‖t‖*‖d0‖ := add_le_add (d1.le_opNorm t) le_rfl
      _ = (‖d1‖+‖d0‖)*‖t‖ := by ring
  change max (Dist.dist (current x) (model x)) (Dist.dist (fderiv ℝ current x) (fderiv ℝ model x))<2*η at gap
  have g0 : ‖d0‖ < 2*η :=
    (dist_eq_norm (current x) (model x)).symm.trans_lt ((le_max_left _ _).trans_lt gap)
  have g1 : ‖d1‖ < 2*η :=
    (dist_eq_norm (fderiv ℝ current x) (fderiv ℝ model x)).symm.trans_lt ((le_max_right _ _).trans_lt gap)
  have feeNN : 0≤fee := (norm_nonneg (fderiv ℝ gathered x-fast)).trans frozen
  have twoPos : 0<2*η := (norm_nonneg d0).trans_lt g0
  refine ⟨hTest.differentiableAt,?_,native_kernel_jet_of_output_germ current test change x dc du Filter.EventuallyEq.rfl⟩
  change max (Dist.dist (test x) (gathered x)) (Dist.dist (fderiv ℝ test x) fast) < _
  rw [dist_eq_norm (test x) (gathered x),dist_eq_norm (fderiv ℝ test x) fast]
  apply max_lt
  · linarith only [valueLe,g0,twoPos,feeNN]
  · have dec : fderiv ℝ test x-fast=(fderiv ℝ test x-fderiv ℝ gathered x)+(fderiv ℝ gathered x-fast) := by abel
    rw [dec]
    exact (norm_add_le (fderiv ℝ test x-fderiv ℝ gathered x) (fderiv ℝ gathered x-fast)).trans_lt (by linarith only [derivLe,g0,g1,frozen])

#print axioms native_changed_row_test_jet

/-- Recover a unit stress in the original kernel using its original
positive energy, uniformly over the same compact family of rows. -/
private theorem native_energy_unit_kernel_recovery
    {X S N : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (g : S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ v:S,v≠0 → 0<g v v)
    (C : X → S →L[ℝ] N) (cc : Continuous C) (onto : ∀ x,Function.Surjective (C x))
    (E : X×S → ℝ) (ce : Continuous E)
    (ep : ∀ x v,v≠0 → 0<E (x,v))
    (scale : ∀ x (v:S) (r:ℝ), E (x,r • v)=r*r*E (x,v))
    (ρ : ℝ) (hρ : 0<ρ) :
    ∃ δ>0,∀ x (F : S→L[ℝ] N),‖F-C x‖≤δ →
      ∀ v∈F.ker,E (x,v)=1 → ∃ u∈(C x).ker,E (x,u)=1 ∧ ‖v-u‖<ρ := by
  classical
  let W := {z : X×S | E z=1}
  have compact : IsCompact W :=
    CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.compact_energy_shell E ce ep scale
  letI : CompactSpace W := isCompact_iff_compactSpace.mp compact
  let k := fun z : W => z.val.1
  let v := fun z : W => z.val.2
  have ck : Continuous k := continuous_fst.comp continuous_subtype_val
  have cv : Continuous v := continuous_snd.comp continuous_subtype_val
  let R := fun z : W => metricRowRightInverse g (C (k z))
  have cr : Continuous R := continuous_iff_continuousAt.mpr fun z =>
    (native_metric_row_right_inverse_smooth g pos (C (k z)) (onto _)).continuousAt.comp (f := C ∘ k) (cc.comp ck).continuousAt
  let a := fun z : W => C (k z) (v z)
  have ca : Continuous a := (cc.comp ck).clm_apply cv
  let w := fun z => v z-R z (a z)
  have cw : Continuous w := cv.sub (cr.clm_apply ca)
  let e := fun z => E (k z,w z)
  have ee : Continuous e := ce.comp (ck.prodMk cw)
  let u := fun z => (Real.sqrt (e z))⁻¹ • w z
  let good := {z : W | 0<e z ∧ Dist.dist (v z) (u z)<ρ}
  have op : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have cu : ContinuousAt u z :=
      ((Real.continuous_sqrt.comp ee).continuousAt.inv₀ (Real.sqrt_pos.mpr hz.1).ne').smul cw.continuousAt
    exact (ee.continuousAt.eventually (Ioi_mem_nhds hz.1)).and
      ((cv.continuousAt.dist cu).eventually (Iio_mem_nhds hz.2))
  have live (z : W) (zero : a z=0) : z∈good := by
    have eqw : w z=v z := by change v z-R z (a z)=v z; rw [zero,map_zero,sub_zero]
    have eqe : e z=1 := by change E (k z,w z)=1; rw [eqw]; exact z.property
    change 0<e z ∧ Dist.dist (v z) ((Real.sqrt (e z))⁻¹ • w z)<ρ
    simpa only [eqe,Real.sqrt_one,inv_one,eqw,one_smul,dist_self] using
      And.intro (zero_lt_one : (0:ℝ)<1) hρ
  let defect := fun z : W => ‖a z‖/(1+‖v z‖)
  have de : Continuous defect :=
    ca.norm.div (continuous_const.add cv.norm)
      (fun z => (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg (v z))).ne')
  have floor : ∃ d>0,∀ z∈goodᶜ,d≤defect z := by
    by_cases has : goodᶜ.Nonempty
    · obtain ⟨z,hz,low⟩ := op.isClosed_compl.isCompact.exists_isMinOn has de.continuousOn
      have nz : a z≠0 := fun h => hz (live z h)
      exact ⟨defect z,div_pos (norm_pos_iff.mpr nz) (by positivity),fun t ht => low ht⟩
    · exact ⟨1,zero_lt_one,fun z hz => (has ⟨z,hz⟩).elim⟩
  obtain ⟨d,hd,lower⟩ := floor
  refine ⟨d/2,half_pos hd,?_⟩
  intro x F «near» t ht unit
  let z : W := ⟨(x,t),unit⟩
  have zero : F t=0 := ht
  have price : ‖a z‖≤(d/2)*‖t‖ := by
    have eq : (C x-F) t=a z := by
      change (C x-F) t=C x t
      rw [ContinuousLinearMap.sub_apply,zero,sub_zero]
    rw [←eq]
    exact ((C x-F).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).le.trans «near») (norm_nonneg t))
  have inside : z∈good := by
    by_contra hn
    have less : defect z≤d/2 := (div_le_iff₀ (by positivity : 0<1+‖t‖)).mpr
      (price.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (half_pos hd).le))
    exact (not_lt_of_ge (lower z hn)) (less.trans_lt (half_lt_self hd))
  have right := metricRowRightInverse_rightInverse g pos (C x) (onto x)
  have wk : w z∈(C x).ker := by
    change C x (t-metricRowRightInverse g (C x) (C x t))=0
    rw [map_sub,right (C x t),sub_self]
  refine ⟨u z,(C x).ker.smul_mem _ wk,?_,?_⟩
  · have h := scale x (w z) ((Real.sqrt (e z))⁻¹)
    have nz := (Real.sqrt_pos.mpr inside.1).ne'
    have sq := Real.sq_sqrt inside.1.le
    change E (x,(Real.sqrt (e z))⁻¹ • w z)=1
    rw [h]
    change (Real.sqrt (e z))⁻¹*(Real.sqrt (e z))⁻¹*e z=1
    field_simp [nz] <;> nlinarith only [sq]
  · simpa only [dist_eq_norm] using inside.2

#print axioms native_energy_unit_kernel_recovery

theorem native_compact_unit_kernel_graph
    {X S N : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (g : S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ v:S,v≠0 → 0<g v v)
    (K : Set X) (hk : IsCompact K)
    (C : X→S→L[ℝ] N) (cc : ContinuousOn C K) (onto : ∀ x∈K,Function.Surjective (C x))
    (E : (↥K)×S → ℝ) (ce : Continuous E) (ep : ∀ x (v:S),v≠0 → 0<E (x,v))
    (scale : ∀ x (v:S) (r:ℝ),E (x,r • v)=r*r*E (x,v)) :
    let B := {z : X×S | ∃ hx : z.1∈K,E (⟨z.1,hx⟩,z.2)=1 ∧ C z.1 z.2=0}
    IsCompact B ∧ ∀ ρ>0,∃ δ>0,∀ x (hx : x∈K) (F : S→L[ℝ] N),
      ‖F-C x‖≤δ → ∀ v∈F.ker,E (⟨x,hx⟩,v)=1 →
      ∃ z : B, z.val.1=x ∧ ‖v-z.val.2‖<ρ ∧ Dist.dist (x,v) z.val<ρ := by
  classical
  intro B
  letI : CompactSpace (↥K) := isCompact_iff_compactSpace.mp hk
  let Ck := fun x : K => C x.val
  have cont : Continuous Ck := continuousOn_iff_continuous_restrict.mp cc
  let P := fun z : (↥K)×S => (z.1.val,z.2)
  have hP : Continuous P := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let active := {z : (↥K)×S | E z=1} ∩ {z | Ck z.1 z.2=0}
  have cact : IsCompact active :=
    (CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.compact_energy_shell E ce ep scale).inter_right
      (isClosed_eq ((cont.comp continuous_fst).clm_apply continuous_snd) continuous_const)
  have eq : B=P '' active := by
    ext z
    constructor
    · rintro ⟨hz,he,hz₀⟩
      exact ⟨(⟨z.1,hz⟩,z.2),⟨he,hz₀⟩,rfl⟩
    · rintro ⟨w,⟨he,hz₀⟩,rfl⟩
      exact ⟨w.1.property,he,hz₀⟩
  have compact : IsCompact B := by rw [eq]; exact cact.image hP
  refine ⟨compact,?_⟩
  intro ρ hρ
  obtain ⟨δ,hδ,back⟩ := native_energy_unit_kernel_recovery g pos Ck cont
    (fun x => onto x.val x.property) E ce ep scale ρ hρ
  refine ⟨δ,hδ,?_⟩
  intro x hx F «near» v hv unit
  obtain ⟨u,hu,eu,cost⟩ := back ⟨x,hx⟩ F «near» v hv unit
  refine ⟨⟨(x,u),⟨hx,eu,hu⟩⟩,rfl,cost,?_⟩
  change Dist.dist ((x,v):X×S) (x,u)<ρ
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm]
  exact cost

#print axioms native_compact_unit_kernel_graph


#print axioms native_metric_row_right_inverse_smooth
#print axioms native_sample_output_change
#print axioms native_kernel_jet_of_output_germ
#print axioms native_kernel_jet_of_local_output_maps
end NativeGauge
end CriticalEmbedding.Installation.TerminalSampledShape
end
