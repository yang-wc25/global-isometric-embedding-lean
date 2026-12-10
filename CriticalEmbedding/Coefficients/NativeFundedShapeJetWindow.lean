import CriticalEmbedding.Coefficients.NativeFundedShapeDomains
import CriticalEmbedding.Endpoint.RealizedShapeHistory
import GlobalEmbedding.Paper.FreeGramRightInverse
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows

/-! The two tubes in this file are in the product operator norm of the
entire stress operator and its spatial derivative. All paid and spare
rows occur in each tube. The material frame is continued by projection
when the actual installed map is smoothed. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Endpoint Installation Installation.PolarGap Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  CriticalEmbedding.Reference CriticalEmbedding.ThirdBatch07.TerminalMixedGram
  Installation.TerminalMetricBudget.InstalledPacket
open scoped Topology ContDiff BigOperators InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

/- Read the carried window directly from its two orthogonal blocks.
The following formulas are the split, packet and derivative lift used by
CarriedTerminalPacket and NativeTerminalGeometry. -/
section JetReaders

variable {q N : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private def jetTerminalWeakInclusion : W →ₗᵢ[ℝ] WithLp 2 (Eu q × W) :=
  let L := ((WithLp.linearEquiv 2 ℝ (Eu q × W)).symm.toLinearMap).comp (LinearMap.inr ℝ (Eu q) W)
  L.isometryOfInner (by
    intro v w
    change inner ℝ (WithLp.toLp 2 ((0:Eu q),v)) (WithLp.toLp 2 ((0:Eu q),w)) = _
    rw [WithLp.prod_inner_apply]
    simp)

private def jetTerminalWeakReader (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) : W →ₗᵢ[ℝ] Eu N :=
  L.comp jetTerminalWeakInclusion

private def jetTerminalNamedAxis (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i : Fin q) : Eu N :=
  L (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin q) ℝ) i,(0:W)))

private theorem jetTerminalNamedAxis_inner (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i j : Fin q) :
    inner ℝ (jetTerminalNamedAxis L i) (jetTerminalNamedAxis L j) = if i=j then 1 else 0 := by
  rw [jetTerminalNamedAxis,jetTerminalNamedAxis,L.inner_map_map,WithLp.prod_inner_apply]
  simpa using orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal i j

private theorem jetTerminalNamedAxis_norm (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i : Fin q) :
    ‖jetTerminalNamedAxis L i‖ = 1 := by
  have h := jetTerminalNamedAxis_inner L i i
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at h
  nlinarith [norm_nonneg (jetTerminalNamedAxis L i)]

end JetReaders

section JetCarriers

variable {n m N : ℕ} {Reg Ord Res Ax Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]
local notation "Src" => Eu n
local notation "Dst" => Eu N

private def jetCarriedMainPacket (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1)) :
    MainPacket Reg (Label data) n N N :=
  packet T data (fun x => jetTerminalWeakReader (L x)) (fun i x => jetTerminalNamedAxis (L x) (receive i))

private def jetCarriedTerminalWindow (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (phase : Fin (m+1) → Src → ℝ) (strength : Fin (m+1) → Src → ℝ)
    (physical : Src → Dst) (w : Window Reg (Label data) Donor Copy n N N) :
    Window Reg (Label data) Donor Copy n N N :=
  {w with
    main := jetCarriedMainPacket T data L receive
    old := nativePosition physical w.center w.scale
    receiverSize := receivingScale data (fun a x => jetTerminalNamedAxis (L x) (receive a))
      (fun a => strength (receive a))
    receiverFirst := receivingFirst data (fun a => fderiv ℝ (phase (receive a)))
    donorPhase := fun j => phase (pay j).castSucc
    donorStrength := fun j y => strength (pay j).castSucc (w.point y)
    donorColumn := fun j y => jetTerminalNamedAxis (L (w.point y)) (pay j).castSucc}

end JetCarriers

section JetLift

variable {n N d : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

private def jetWithNativeTangentLift (w : Window Reg Lab Donor Copy n d N) :
    Window Reg Lab Donor Copy n d N :=
  {w with lift:=fun x => freeGramRightInverse (fderiv ℝ w.old (undoTerminalPoint w x))}

end JetLift

section FourPart

private local instance fundedJetEuMapNorm {n q : ℕ} : NormedAddCommGroup (Eu n →L[ℝ] Eu q) := inferInstance
private local instance fundedJetEuMapSpace {n q : ℕ} : NormedSpace ℝ (Eu n →L[ℝ] Eu q) := inferInstance
private local instance fundedJetHeldShapeNorm {n q : ℕ} : NormedAddCommGroup (HeldShapeTensor n q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance fundedJetHeldShapeSpace {n q : ℕ} : NormedSpace ℝ (HeldShapeTensor n q) := inferInstance
private local instance fundedJetStressMapNorm {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (S →L[ℝ] Eu q) := inferInstance
private local instance fundedJetStressMapSpace {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (S →L[ℝ] Eu q) := inferInstance
private local instance fundedJetReadOpNorm {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (HeldShapeTensor n q →L[ℝ] S →L[ℝ] Eu q) :=
  ContinuousLinearMap.toNormedAddCommGroup


variable {n m q : ℕ} {Reg Ord Res Ax Mode Site Donor Copy S : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)]
  [∀ x, CompleteSpace (Fib x)]

local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)

/-- Buy the size of the old-frame gain first. After the history is
fixed, choose both permissible late errors. The window then uses its
own acceleration, firsts, receiving axes, old position and material
frame. A constant from centering the genuine terminal position has no
effect on either part of the measured first jet. -/
theorem exists_funded_packet_jet_room
    (J : ℕ) (hJ : 1≤J) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (init : MainPacket.Event (Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K⊆Ω)
    (hp : ∀ i,ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (he : ∀ i,ContDiffOn ℝ ∞ (materialEventPhase T base i) Ω) (hi : ∀ i,0 ≤ init i)
    (radius : ℝ) (hr : 0<radius) :
    ∃ Cmin≥(1:ℝ), ∀ C≥Cmin, ∀ hist : ShapePrices, ∃ η>(0:ℝ), ∃ δ>(0:ℝ),
    ∀ (wt : Ord→X→ℝ) (amp energy : X→ℝ) (ro : Ord→ℝ) (rp rt : ℝ),
    let data := { base with
      ordinaryWeight := wt, pulseAmplitude := amp, pulseEnergy := energy,
      ordinaryRatio := ro, pulseRatio := rp, terminalRatio := rt }
    ∀ (a b : Res → (x : X) → Fin 2 → Fib x), T.PreservesEnergy a b →
    let Tact := {T with cosAccel:=a,sinAccel:=b}
    ∀ (w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (Q : ∀ x,Fib x →ₗᵢ[ℝ] Y) (axis : Ax → X → Y) (ρ phase : Ax → X → ℝ),
      w.main = packet Tact data Q axis →
      w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i => fderiv ℝ (phase i)) →
      (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
    ∀ (frame : OldFrame n (criticalDim n) q) (A : ℝ),
      w.C=C → w.μ=A*rt → w.μ≤η → w.eOld+w.t+w.μ≤δ →
      ShapeInputs J K Ω init hist w frame →
    ∀ (F : X→Y) (offset : Y), EqOn F (fun x => (w.old+w.Z) x-offset) w.domain →
      let oldShape := physicalMaterialShapeRow j w.μ F (terminalCarrierFrame w frame)
        (terminalHeldStrength frame w.C)
      let model := terminalModelShape j w frame
      ∀ y∈w.observations, DifferentiableAt ℝ oldShape y ∧ DifferentiableAt ℝ model y ∧
        dist (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y) < radius/2 ∧
        ∀ target : (S →L[ℝ] Eu q) × (X →L[ℝ] (S →L[ℝ] Eu q)),
          dist (physicalShapeJetAt model y) target ≤ radius/4 →
          dist (physicalShapeJetAt oldShape y) target < 3*radius/4 := by
  obtain ⟨K₀,hK₀,fit⟩ := exists_fourPart_terminalPhysicalShape_budget.{_, _, _, _, _, _, _, _, _, _, 0}
    (κ:=Donor) (G:=Copy) (q:=q) J hJ j T base init K Ω hK hΩ hKΩ hp he hi
  let gain := ‖terminalTensorStressRead (q:=q) j‖
  obtain ⟨c,hc,guard⟩ := exists_terminalShape_guard_prices (ρ:=radius/2) (gain:=gain)
    (K₀:=K₀) (half_pos hr) (norm_nonneg (terminalTensorStressRead (q:=q) j)) hK₀.le
  refine ⟨c,hc,?_⟩
  intro C hC hist
  obtain ⟨η,hη,k,hk,run⟩ := fit C (hc.trans hC) hist
  obtain ⟨δ,hδ,late⟩ := guard C hC k hk.le
  refine ⟨η,hη,δ,hδ,?_⟩
  intro wt amp energy ro rp rt data a b keep Tact w Q axis ρ phase hmain hsize hfirst hnorm
    frame A sameC sameμ small wlate inputs F offset centered oldShape model y hy
  obtain ⟨realDiff,modelDiff,paid⟩ :=
    (run wt amp energy ro rp rt w frame A a b Q axis ρ phase keep hmain hsize
      hfirst sameC sameμ small hnorm inputs).2.1 y hy
  have eqjet : EqOn (physicalShapeJetAt oldShape)
      (physicalShapeJetAt (terminalPhysicalShape j w frame)) w.domain :=
    ReachedShape.translated_material_shape_jet j w.μ F (w.old+w.Z) offset w.domain
      inputs.valid.openDomain centered (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C)
  have eqshape : EqOn oldShape (terminalPhysicalShape j w frame) w.domain :=
    fun z hz => congrArg Prod.fst (eqjet hz)
  have hv : y∈w.domain := inputs.valid.observed hy
  have oldDiff : DifferentiableAt ℝ oldShape y :=
    (realDiff.hasFDerivAt.congr_of_eventuallyEq
      (eqshape.eventuallyEq_of_mem (inputs.valid.openDomain.mem_nhds hv))).differentiableAt
  have nonneg : 0≤w.eOld+w.t+w.μ :=
    add_nonneg (add_nonneg inputs.valid.oldError_nonneg inputs.valid.t_nonneg) inputs.valid.μ_pos.le
  have guard₀ := late (w.eOld+w.t+w.μ) 0 nonneg wlate (by positivity)
  have close : dist (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y)<radius/2 := by
    rw [eqjet hv]
    exact paid.trans_lt (by simpa only [gain,add_zero] using guard₀)
  refine ⟨oldDiff,modelDiff,close,?_⟩
  intro target htarget
  exact (dist_triangle (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y) target).trans_lt
    (by linarith only [close,htarget])

/-- Buy the size of the old-frame gain first. After the history is
fixed, choose both permissible late errors. The window then uses its
own acceleration, firsts, receiving axes, old position and material
frame. A constant from centering the genuine terminal position has no
effect on either part of the measured first jet. -/
theorem exists_funded_realized_jet_room
    (J : ℕ) (hJ : 1≤J) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (init : MainPacket.Event (Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K⊆Ω)
    (hp : ∀ i,ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (he : ∀ i,ContDiffOn ℝ ∞ (materialEventPhase T base i) Ω) (hi : ∀ i,0 ≤ init i)
    (radius : ℝ) (hr : 0<radius) :
    ∃ Cmin≥(1:ℝ), ∀ C≥Cmin, ∀ hist : ShapePrices, ∃ η>(0:ℝ), ∃ δ>(0:ℝ),
    ∀ (wt : Ord→X→ℝ) (amp energy : X→ℝ) (ro : Ord→ℝ) (rp rt : ℝ),
    let data := { base with
      ordinaryWeight := wt, pulseAmplitude := amp, pulseEnergy := energy,
      ordinaryRatio := ro, pulseRatio := rp, terminalRatio := rt }
    ∀ (a b : Res → (x : X) → Fin 2 → Fib x), T.PreservesEnergy a b →
    let Tact := {T with cosAccel:=a,sinAccel:=b}
    ∀ (start : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (L : ∀ x,WithLp 2 (Eu (m+1) × Fib x) →ₗᵢ[ℝ] Y) (recv : Ax→Fin (m+1))
      (pay : Donor→Fin m) (phase strength : Fin (m+1)→X→ℝ) (old : X→Y) (V obs : Set X),
    let w := workingShapeWindow (jetWithNativeTangentLift
      (jetCarriedTerminalWindow Tact data L recv pay phase strength old start)) V obs
    ∀ (frame : OldFrame n (criticalDim n) q) (A : ℝ),
      w.C=C → w.μ=A*rt → w.μ≤η → w.eOld+w.t+w.μ≤δ →
      ShapeInputs J K Ω init hist w frame →
    ∀ (F : X→Y) (offset : Y), EqOn F (fun x => (w.old+w.Z) x-offset) V →
      let oldShape := physicalMaterialShapeRow j w.μ F (terminalCarrierFrame w frame)
        (terminalHeldStrength frame w.C)
      let model := terminalModelShape j w frame
      ∀ y∈obs, DifferentiableAt ℝ oldShape y ∧ DifferentiableAt ℝ model y ∧
        dist (physicalShapeJetAt oldShape y) (physicalShapeJetAt model y) < radius/2 ∧
        ∀ target : (S →L[ℝ] Eu q) × (X →L[ℝ] (S →L[ℝ] Eu q)),
          dist (physicalShapeJetAt model y) target ≤ radius/4 →
          dist (physicalShapeJetAt oldShape y) target < 3*radius/4 := by
  obtain ⟨c,hc,buy⟩ := exists_funded_packet_jet_room (Donor:=Donor) (Copy:=Copy) (q:=q)
    J hJ j T base init K Ω hK hΩ hKΩ hp he hi radius hr
  refine ⟨c,hc,?_⟩
  intro C hC hist
  obtain ⟨η,hη,δ,hδ,run⟩ := buy C hC hist
  refine ⟨η,hη,δ,hδ,?_⟩
  intro wt amp energy ro rp rt data a b keep Tact start L recv pay phase strength old V obs w
  exact run wt amp energy ro rp rt a b keep w (fun x => jetTerminalWeakReader (L x))
    (fun i x => jetTerminalNamedAxis (L x) (recv i))
    (fun i => strength (recv i)) (fun i => phase (recv i)) rfl rfl rfl
    (fun x _ i => jetTerminalNamedAxis_norm (L (w.point x)) (recv i.val))

end FourPart

section Smooth

variable {n q : ℕ} {S M «ι» : Type*} [Fintype «ι»] [TopologicalSpace M]
  [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Shape" => S →L[ℝ] Eu q
local notation "Table" => (Shape) × (X →L[ℝ] (Shape))

/-- The smoothing tolerance is chosen from the same radius before the
reached correction and the smoothing scale. The continued normal frame
and the spatial derivative are those of the actual smoothed immersion. -/
theorem exists_funded_smoothed_jet_room (g : CriticalEmbedding.Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (R radius : ℝ) (hr : 0<radius) :
    ∃ cap>(0:ℝ), cap≤1 ∧ ∀ (c : «ι»→X) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ μ : ℝ,0<μ → μ≤1 → ∀ (F W : M→Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      ‖atlas.lowPosition c s W hW‖≤cap → ∀ (m : ℕ) (b : ℝ), 0<b → 2*b≤atlas.radius →
    ∀ «D» : SymmetricTensorSection (I:=IM) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) atlas.part atlas.chart atlas.cutoff W «D»
    let current := installedPosition F pair.1 ((s:ℝ)*μ)
    ∀ (i : «ι») (O : Set X), IsOpen O → O⊆atlas.observationSet c s i →
    let chart := atlas.chart i
    let f := nativePosition (F ∘ (chart.symm : X→M)) (c i) s
    let fbar := nativePosition (current ∘ (chart.symm : X→M)) (c i) s
    (∀ y∈O, ‖iteratedFDeriv ℝ 2 f y‖≤R ∧ ‖iteratedFDeriv ℝ 3 f y‖≤R) →
    ∀ (frame : X→Eu q→L[ℝ] Y) (strength : X→Eu q→L[ℝ] Eu q),
    let ν := physicalShapeColumns frame strength
    (∀ k y,y∈O → DifferentiableAt ℝ (ν k) y ∧ ν k y∈firstJetNormal (fderiv ℝ f y) ∧
      ‖ν k y‖≤R ∧ ‖fderiv ℝ (ν k) y‖≤R) →
    let actual := physicalMaterialShapeRow j μ f frame strength
    let smoothed := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
    ∀ y∈O, DifferentiableAt ℝ actual y → ∀ target : Table,
      dist (physicalShapeJetAt actual y) target ≤ 3*radius/4 →
      dist (physicalShapeJetAt smoothed y) target < radius := by
  obtain ⟨cap,hcap,unit,pay⟩ := ReachedShape.smoothed_material_shape_jet_window g atlas q j R
    (radius/4) (by positivity)
  refine ⟨cap,hcap,unit,?_⟩
  intro c s hs μ hp hμ F W hF hW metric size m b hb hbuf «D» pair current i O ho sub chart f fbar jets
    frame strength ν columns actual smoothed y hy differentiable target old
  have nearby := pay c s hs μ hp hμ F W hF hW metric size m b hb hbuf «D» i O ho sub
    jets frame strength columns y hy differentiable
  exact (dist_triangle (physicalShapeJetAt smoothed y) (physicalShapeJetAt actual y) target).trans_lt
    (by linarith only [nearby,old])

end Smooth

#print axioms exists_funded_realized_jet_room
#print axioms exists_funded_smoothed_jet_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
