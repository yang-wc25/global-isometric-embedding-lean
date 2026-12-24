import CriticalEmbedding.Feedback.Neon2MainCbkAggregate
import CriticalEmbedding.Feedback.Neon2MainSlotConditioning
import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
import CriticalEmbedding.Feedback.Neon2MainDrivenStages


noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical RealInnerProductSpace
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2MainSlotConditioning
open CriticalEmbedding.Feedback.Neon2MainRatioLipschitz

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section UniformHalfRadius

universe uM uL

private theorem abstract_family_halfRadius_conditioning_bounds
    {n m h N : ℕ} {M : Type uM} {L : Type uL} {A : Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {f : M → E N} {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {B : L → Set A} {mat : L → A → M}
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Module.Basis (Fin n) ℝ (E n)}
    (hmet_pos : ∀ w : S, w ≠ 0 → 0 < met w w)
    {packet : L → A → S →L[ℝ] (E (m + 1) × E N)}
    {angular : L → A → E n →L[ℝ] S →L[ℝ] (E (m + 1) × E N)}
    {σ : L → A → S} {sg : L → Bool → A → ℝ} {r : ℝ}
    {law : ∀ i : L, B i → ∀ d, Measure (NativeMarkSource 96 d)}
    {L_body : ∀ d, Set (NativeMarkSource 96 d)}
    (rooms : ∀ i : L, Bool → Finset (ReferenceOutputRoom f (B i) (mat i) names))
    (tmpl : ∀ (i : L) (side : Bool) (room : rooms i side),
      ReferenceOutputRoom.SamplingTemplate room.val j met eb
        (packet i) (angular i) (σ i) (sg i side) (law i) (fun _ d => L_body d) r)
    (cp : ∀ i : L, ContinuousOn (packet i) (B i))
    (ca : ∀ i : L, ContinuousOn (angular i) (B i))
    (compact : ∀ d, IsCompact (L_body d)) :
    ∃ floor cap_ang freq Bβ B_left : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧
      (∀ (i : L) (side : Bool) (room : rooms i side) (k : (tmpl i side room).centers),
        let nominal := fun q : A × ((E h) →L[ℝ] (E h)) =>
          (q, (outputOrbitShape (room.val.shape (packet i)) q,
               outputOrbitJet (room.val.jet (angular i)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E h), z_anc ∈ (tmpl i side room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_body ((tmpl i side room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((tmpl i side room).cell k).sectionPoint w + scale • t)
              let ξ := ((tmpl i side room).source k.val).chart (1, ((tmpl i side room).cell k).angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • ((tmpl i side room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • ((tmpl i side room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • ((tmpl i side room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ freq ∧
              ‖(fun l : Fin 2 => gain • ((tmpl i side room).cell k).right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • ((tmpl i side room).cell k).left pt l‖ ≤ B_left)) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ B_gram B_comp : ℝ, 0 < B_gram ∧ 0 < B_comp ∧
          ∀ (i : L) (side : Bool) (room : rooms i side) (k : (tmpl i side room).centers),
            let nominal := fun q : A × ((E h) →L[ℝ] (E h)) =>
              (q, (outputOrbitShape (room.val.shape (packet i)) q,
                   outputOrbitJet (room.val.jet (angular i)) q))
            ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E h), z_anc ∈ (tmpl i side room).window k →
              ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
                (∃ R_inv : (E h) →L[ℝ] S,
                  w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E h) ∧ ‖R_inv‖ ≤ I_row) →
                ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_body ((tmpl i side room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                  let pt := (w, ((tmpl i side room).cell k).sectionPoint w + scale • t)
                  let ξ := ((tmpl i side room).source k.val).chart (1, ((tmpl i side room).cell k).angle pt)
                  let pair := nativePhysicalPair j met eb w.2.1 w.2.2 ξ (((tmpl i side room).cell k).right pt) (((tmpl i side room).cell k).left pt)
                  gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
                  ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (E n))
                    (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j w.2.1 (α • ξ)) ≤ B_comp := by
  classical
  let Out := E h
  let Idx := Σ (i : L) (side : Bool) (room : rooms i side), (tmpl i side room).centers
  let P_pred : Idx → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun idx fl ca fr bβ bl =>
    let i := idx.1
    let side := idx.2.1
    let room := idx.2.2.1
    let k := idx.2.2.2
    let T := tmpl i side room
    let cell := T.cell k
    let src := T.source k.val
    let nominal := fun q : A × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (packet i)) q,
           outputOrbitJet (room.val.jet (angular i)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_body cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := src.chart (1, cell.angle pt)
          let gain := radialGainFactor n α / α
          (∀ u : E n,
            fl * ‖u‖ ^ 2 ≤ markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
          ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ ca ∧
          ‖markHessianForm (α • cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ ca ∧
          ‖α • ξ‖ ≤ fr ∧
          ‖(fun l : Fin 2 => gain • cell.right pt l)‖ ≤ bβ ∧
          (∀ l : Fin 2, ‖gain⁻¹ • cell.left pt l‖ ≤ bl)
  let Q_pred : Idx → ℝ → ℝ → ℝ → Prop := fun idx I_row bg bc =>
    let i := idx.1
    let side := idx.2.1
    let room := idx.2.2.1
    let k := idx.2.2.2
    let T := tmpl i side room
    let cell := T.cell k
    let src := T.source k.val
    let nominal := fun q : A × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (packet i)) q,
           outputOrbitJet (room.val.jet (angular i)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        (∃ R_inv : Out →L[ℝ] S,
          w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_body cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := src.chart (1, cell.angle pt)
          let pair := nativePhysicalPair j met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
          gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ bg ∧
          ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (E n))
            (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j w.2.1 (α • ξ)) ≤ bc
  have hPmono : ∀ idx fl₁ fl₂ ca₁ ca₂ fr₁ fr₂ bβ₁ bβ₂ bl₁ bl₂,
      fl₂ ≤ fl₁ → ca₁ ≤ ca₂ → fr₁ ≤ fr₂ → bβ₁ ≤ bβ₂ → bl₁ ≤ bl₂ →
      P_pred idx fl₁ ca₁ fr₁ bβ₁ bl₁ → P_pred idx fl₂ ca₂ fr₂ bβ₂ bl₂ := by
    intro idx fl₁ fl₂ ca₁ ca₂ fr₁ fr₂ bβ₁ bβ₂ bl₁ bl₂ hfl hca hfr hbβ hbl hP
      z_anc hz w hw scale hscale t ht α hα
    have hval := hP z_anc hz w hw scale hscale t ht α hα
    exact ⟨fun u => (mul_le_mul_of_nonneg_right hfl (sq_nonneg ‖u‖)).trans (hval.1 u),
      hval.2.1.trans hca, hval.2.2.1.trans hca, hval.2.2.2.1.trans hfr, hval.2.2.2.2.1.trans hbβ, fun l => (hval.2.2.2.2.2 l).trans hbl⟩
  have hQmono : ∀ idx I bg₁ bg₂ bc₁ bc₂, bg₁ ≤ bg₂ → bc₁ ≤ bc₂ →
      Q_pred idx I bg₁ bc₁ → Q_pred idx I bg₂ bc₂ := by
    intro idx I bg₁ bg₂ bc₁ bc₂ hbg hbc hQ z_anc hz w hw hinv scale hscale t ht α hα
    have qval := hQ z_anc hz w hw hinv scale hscale t ht α hα
    exact ⟨qval.1.trans hbg, qval.2.trans hbc⟩
  have hEach : ∀ idx : Idx, ∃ fl ca fr bβ bl : ℝ,
      0 < fl ∧ 0 < ca ∧ 0 < fr ∧ 0 < bβ ∧ 0 < bl ∧ P_pred idx fl ca fr bβ bl ∧
      ∀ I : ℝ, 0 ≤ I → ∃ bg bc : ℝ, 0 < bg ∧ 0 < bc ∧ Q_pred idx I bg bc := by
    rintro ⟨i, side, room, k⟩
    exact cell_halfRadius_conditioning_bounds (tmpl i side room)
      (hmet_pos)
      (cp i) (ca i) (fun _ d => compact d) k
  obtain ⟨floor, cap_ang, freq, Bβ, B_left, hfl, hca, hfr, hbβ, hbl, hPall, hQall⟩ :=
    finite_halfRadius_conditioning_bounds P_pred Q_pred hPmono hQmono hEach
  refine ⟨floor, cap_ang, freq, Bβ, B_left, hfl, hca, hfr, hbβ, hbl,
    fun i side room k => hPall ⟨i, side, room, k⟩,
    fun I hI => ?_⟩
  obtain ⟨B_gram, B_comp, hbg, hbc, hQ⟩ := hQall I hI
  exact ⟨B_gram, B_comp, hbg, hbc, fun i side room k => hQ ⟨i, side, room, k⟩⟩

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

set_option backward.isDefEq.respectTransparency true in
/-- **Stage-A + Stage-B/C Finite Aggregation of Half-Radius Conditioning Bounds across `cbk`**:
Produces ONE Stage-A 5-tuple `(floor, cap_ang, freq, Bβ, B_left)` (strictly independent of
`shapeOrder`, `I_row`, `Fout`, `eScale`, and `state`) and ONE Stage-B/C map
`I_row ↦ (B_gram, B_comp)` valid uniformly across ALL `(i, side, room, k)` cells of `cbk`! -/
theorem cbk_halfRadius_conditioning_bounds
    {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {eb : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n) eb
      (fun idx (_ : nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i))) :
    ∃ floor cap_ang freq Bβ B_left : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧
      (∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E qFrame), z_anc ∈ (cbk.template i side room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall ((cbk.template i side room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((cbk.template i side room).cell k).sectionPoint w + scale • t)
              let ξ := ((cbk.template i side room).source k.val).chart (1, ((cbk.template i side room).cell k).angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • ((cbk.template i side room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • ((cbk.template i side room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • ((cbk.template i side room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ freq ∧
              ‖(fun l : Fin 2 => gain • ((cbk.template i side room).cell k).right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • ((cbk.template i side room).cell k).left pt l‖ ≤ B_left)) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ B_gram B_comp : ℝ, 0 < B_gram ∧ 0 < B_comp ∧
          ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
            let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame)) =>
              (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
                   outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
            ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E qFrame), z_anc ∈ (cbk.template i side room).window k →
              ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
                (∃ R_inv : (E qFrame) →L[ℝ] StressCoordinateModel n,
                  w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E qFrame) ∧ ‖R_inv‖ ≤ I_row) →
                ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall ((cbk.template i side room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                  let pt := (w, ((cbk.template i side room).cell k).sectionPoint w + scale • t)
                  let ξ := ((cbk.template i side room).source k.val).chart (1, ((cbk.template i side room).cell k).angle pt)
                  let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) eb w.2.1 w.2.2 ξ (((cbk.template i side room).cell k).right pt) (((cbk.template i side room).cell k).left pt)
                  gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
                  ContinuousLinearMap.opNorm (E := StrongDual ℝ (w.2.1).ker) (F := StrongDual ℝ (E n))
                    (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w.2.1 (α • ξ)) ≤ B_comp :=
  abstract_family_halfRadius_conditioning_bounds
    (m := inv.beforePulse) (h := qFrame) (N := 2 * n - 1)
    (A := HeldChartMark (E n) (n / 20) × StressCoordinateModel n)
    (S := StressCoordinateModel n)
    (f := f) (names := names)
    (B := fun idx => nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
      (originalCutoffBody atlas chart idx))
    (mat := fun idx w => (extChartAt 𝓘(ℝ, E n) (chart idx)).symm w.1.1)
    (j := j₀) (met := registeredStressCoordinateMetric n)
    (eb := eb) (registeredStressCoordinateMetric_positive n)
    (packet := fun idx w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ w.1)
    (angular := fun idx w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ w.1)
    (σ := fun _ => Prod.snd)
    (sg := fun _ side _ => if side then (1 : ℝ) else -1)
    (r := r)
    (law := fun idx _ k => (volume : Measure (NativeMarkSource 96 k)))
    (L_body := nativeSamplingUnitBall)
    cbk.rooms cbk.template hsmoothShape hsmoothJet nativeSamplingUnitBall_compact

end UniformHalfRadius
end CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
