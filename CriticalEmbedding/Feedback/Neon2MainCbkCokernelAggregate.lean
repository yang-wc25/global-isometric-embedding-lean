import CriticalEmbedding.Feedback.PositiveProjectionPrice
import CriticalEmbedding.Feedback.RadialSamplingPrice
import CriticalEmbedding.Coefficients.NativeMeasuredFrozenTemplates
import CriticalEmbedding.Feedback.Neon2MainCokernelFloor

/-!
# Finite `cbk` Half-Radius Cokernel & Box Aggregation (`Neon2MainCbkCokernelAggregate`)

Aggregates `Neon2MainCokernelFloor.cell_halfRadius_cokernel_and_box_bounds` across
`cbk : OriginalTerminalTemplates` via a fully abstract finite-family helper
(`abstract_family_halfRadius_cokernel_and_box_bounds`) that strips out all
`OriginalTerminalTemplates` / `nominalPacketShape` parameters from the aggregation proof.
-/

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

namespace CriticalEmbedding.Feedback.Neon2MainCbkAggregate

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
open CriticalEmbedding.Feedback.Neon2MainCokernelFloor

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section CbkCokernelAggregation

universe uM uL

private theorem abstract_family_halfRadius_cokernel_and_box_bounds
    {n m h N : ℕ} {M : Type uM} {L : Type uL} {A : Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (hDimS : Module.finrank ℝ S = h + n)
    {f : M → E N} {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {B : L → Set A} {mat : L → A → M}
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {packet : L → A → S →L[ℝ] (E (m + 1) × E N)}
    {angular : L → A → E n →L[ℝ] S →L[ℝ] (E (m + 1) × E N)}
    {σ : L → A → S} {sg : L → Bool → A → ℝ} {r : ℝ}
    {law : ∀ i : L, B i → ∀ d, Measure (NativeMarkSource 96 d)}
    {L_body : ∀ d, Set (NativeMarkSource 96 d)}
    (rooms : ∀ i : L, Bool → Finset (ReferenceOutputRoom f (B i) (mat i) names))
    (tmpl : ∀ (i : L) (side : Bool) (room : rooms i side),
      ReferenceOutputRoom.SamplingTemplate room.val j met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (packet i) (angular i) (σ i) (sg i side) (law i) (fun _ d => L_body d) r)
    (cp : ∀ i : L, ContinuousOn (packet i) (B i))
    (ca : ∀ i : L, ContinuousOn (angular i) (B i))
    (compact : ∀ d, IsCompact (L_body d)) :
    ∃ c_pd M_ξ M_br M_ll : ℝ,
      0 < c_pd ∧ 0 < M_ξ ∧ 0 < M_br ∧ 0 < M_ll ∧
      (∀ (i : L) (side : Bool) (room : rooms i side) (k : (tmpl i side room).centers),
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E h), z_anc ∈ (tmpl i side room).window k →
          ∀ w, dist w ((fun q : A × ((E h) →L[ℝ] (E h)) =>
          (q, (outputOrbitShape (room.val.shape (packet i)) q,
               outputOrbitJet (room.val.jet (angular i)) q))) z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_body ((tmpl i side room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((tmpl i side room).cell k).sectionPoint w + scale • t)
              let ξ := α • ((tmpl i side room).source k.val).chart (1, ((tmpl i side room).cell k).angle pt)
              let H := α • ((tmpl i side room).cell k).hessian pt
              (∀ v : EuclideanSpace ℂ (Fin n),
                c_pd * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
              ‖ξ‖ ≤ M_ξ ∧ (∀ a : Fin 2, ‖((tmpl i side room).cell k).right pt a‖ ≤ M_br) ∧ (∀ a : Fin 2, ‖((tmpl i side room).cell k).left pt a‖ ≤ M_ll) ∧
              Module.finrank ℝ (mixedStressPencil j w.2.1 ξ).ker = 2 ∧
              NativePhysicalSampleAt j met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis w.2.1 w.2.2 ξ (((tmpl i side room).cell k).right pt) (((tmpl i side room).cell k).left pt) H) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ c_intr : ℝ, 0 < c_intr ∧
          ∀ (i : L) (side : Bool) (room : rooms i side) (k : (tmpl i side room).centers),
            ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E h), z_anc ∈ (tmpl i side room).window k →
              ∀ w, dist w ((fun q : A × ((E h) →L[ℝ] (E h)) =>
              (q, (outputOrbitShape (room.val.shape (packet i)) q,
                   outputOrbitJet (room.val.jet (angular i)) q))) z_anc.val) ≤ r / 2 →
                (∃ R_inv : (E h) →L[ℝ] S,
                  w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E h) ∧ ‖R_inv‖ ≤ I_row) →
                ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_body ((tmpl i side room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                  let pt := (w, ((tmpl i side room).cell k).sectionPoint w + scale • t)
                  let ξ := α • ((tmpl i side room).source k.val).chart (1, ((tmpl i side room).cell k).angle pt)
                  ∀ q : S, c_intr * ‖q‖ ^ 2 ≤ intrCokernelQuad j w.2.1 ξ (((tmpl i side room).cell k).left pt) q := by
  classical
  let Out := E h
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Idx := Σ (i : L) (side : Bool) (room : rooms i side), (tmpl i side room).centers
  let P_pred : Idx → ℝ → ℝ → ℝ → ℝ → Prop := fun idx cp_v mx mbr mll =>
    let i := idx.1; let side := idx.2.1; let room := idx.2.2.1; let k := idx.2.2.2
    let T := tmpl i side room; let cell := T.cell k; let src := T.source k.val
    let nominal := fun q : A × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (packet i)) q,
           outputOrbitJet (room.val.jet (angular i)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_body cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := α • src.chart (1, cell.angle pt)
          let H := α • cell.hessian pt
          (∀ v : EuclideanSpace ℂ (Fin n),
            cp_v * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
          ‖ξ‖ ≤ mx ∧ (∀ a : Fin 2, ‖cell.right pt a‖ ≤ mbr) ∧ (∀ a : Fin 2, ‖cell.left pt a‖ ≤ mll) ∧
          Module.finrank ℝ (mixedStressPencil j w.2.1 ξ).ker = 2 ∧
          NativePhysicalSampleAt j met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt) H
  let Q_pred : Idx → ℝ → ℝ → Prop := fun idx I_row ci =>
    let i := idx.1; let side := idx.2.1; let room := idx.2.2.1; let k := idx.2.2.2
    let T := tmpl i side room; let cell := T.cell k; let src := T.source k.val
    let nominal := fun q : A × (Out →L[ℝ] Out) =>
      (q, (outputOrbitShape (room.val.shape (packet i)) q,
           outputOrbitJet (room.val.jet (angular i)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
        (∃ R_inv : Out →L[ℝ] S,
          w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
        ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_body cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          let pt := (w, cell.sectionPoint w + scale • t)
          let ξ := α • src.chart (1, cell.angle pt)
          ∀ q : S, ci * ‖q‖ ^ 2 ≤ intrCokernelQuad j w.2.1 ξ (cell.left pt) q
  have hPmono : ∀ idx c₁ c₂ m₁ m₂ b₁ b₂ l₁ l₂, c₂ ≤ c₁ → m₁ ≤ m₂ → b₁ ≤ b₂ → l₁ ≤ l₂ →
      P_pred idx c₁ m₁ b₁ l₁ → P_pred idx c₂ m₂ b₂ l₂ := by
    intro idx c₁ c₂ m₁ m₂ b₁ b₂ l₁ l₂ hc hm hb hl hP z_anc hz w hw sc hsc t ht α hα
    have hCell := hP z_anc hz w hw sc hsc t ht α hα
    exact ⟨fun v => (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v‖)).trans (hCell.1 v),
      hCell.2.1.trans hm, fun a => (hCell.2.2.1 a).trans hb,
      fun a => (hCell.2.2.2.1 a).trans hl, hCell.2.2.2.2⟩
  have hQmono : ∀ idx I c₁ c₂, c₂ ≤ c₁ → Q_pred idx I c₁ → Q_pred idx I c₂ := by
    intro idx I c₁ c₂ hc hQ z_anc hz w hw hinv sc hsc t ht α hα
    exact fun q => (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖q‖)).trans (hQ z_anc hz w hw hinv sc hsc t ht α hα q)
  have hEach : ∀ idx : Idx, ∃ c m b l : ℝ, 0 < c ∧ 0 < m ∧ 0 < b ∧ 0 < l ∧ P_pred idx c m b l ∧
      ∀ I : ℝ, 0 ≤ I → ∃ ci : ℝ, 0 < ci ∧ Q_pred idx I ci := by
    intro idx
    exact cell_halfRadius_cokernel_and_box_bounds hDimS (tmpl idx.1 idx.2.1 idx.2.2.1)
      (cp idx.1) (ca idx.1) (fun _ d => compact d) idx.2.2.2
  have hc := finite_halfRadius_cokernel_and_box_bounds P_pred Q_pred hPmono hQmono hEach
  have hm := hc.choose_spec
  have hb := hm.choose_spec
  have hl := hb.choose_spec
  have laws := hl.choose_spec
  refine ⟨hc.choose, hm.choose, hb.choose, hl.choose, laws.1, laws.2.1, laws.2.2.1, laws.2.2.2.1,
    fun i side room k => laws.2.2.2.2.1 ⟨i, side, room, k⟩, fun I hI => ?_⟩
  have hQ := laws.2.2.2.2.2 I hI
  exact ⟨hQ.choose, hQ.choose_spec.1, fun i side room k => hQ.choose_spec.2 ⟨i, side, room, k⟩⟩

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

set_option backward.isDefEq.respectTransparency true in
/-- Finite `cbk` aggregation of `Neon2MainCokernelFloor.cell_halfRadius_cokernel_and_box_bounds`. -/
theorem cbk_halfRadius_cokernel_and_box_bounds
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
    {qFrame : ℕ} (hDimS : Module.finrank ℝ (StressCoordinateModel n) = qFrame + n)
    {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r : ℝ}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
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
    ∃ c_pd M_ξ M_br M_ll : ℝ,
      0 < c_pd ∧ 0 < M_ξ ∧ 0 < M_br ∧ 0 < M_ll ∧
      (∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E qFrame), z_anc ∈ (cbk.template i side room).window k →
          ∀ w, dist w ((fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))) z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall ((cbk.template i side room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((cbk.template i side room).cell k).sectionPoint w + scale • t)
              let ξ := α • ((cbk.template i side room).source k.val).chart (1, ((cbk.template i side room).cell k).angle pt)
              let H := α • ((cbk.template i side room).cell k).hessian pt
              (∀ v : EuclideanSpace ℂ (Fin n),
                c_pd * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ phaseImaginaryWeight H *ᵥ (fun l => v l)).re) ∧
              ‖ξ‖ ≤ M_ξ ∧ (∀ a : Fin 2, ‖((cbk.template i side room).cell k).right pt a‖ ≤ M_br) ∧ (∀ a : Fin 2, ‖((cbk.template i side room).cell k).left pt a‖ ≤ M_ll) ∧
              Module.finrank ℝ (mixedStressPencil j₀ w.2.1 ξ).ker = 2 ∧
              NativePhysicalSampleAt j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis w.2.1 w.2.2 ξ (((cbk.template i side room).cell k).right pt) (((cbk.template i side room).cell k).left pt) H) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ c_intr : ℝ, 0 < c_intr ∧
          ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
            ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E qFrame), z_anc ∈ (cbk.template i side room).window k →
              ∀ w, dist w ((fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame)) =>
              (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
                   outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                    (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))) z_anc.val) ≤ r / 2 →
                (∃ R_inv : (E qFrame) →L[ℝ] StressCoordinateModel n,
                  w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E qFrame) ∧ ‖R_inv‖ ≤ I_row) →
                ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall ((cbk.template i side room).cell k).d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                  let pt := (w, ((cbk.template i side room).cell k).sectionPoint w + scale • t)
                  let ξ := α • ((cbk.template i side room).source k.val).chart (1, ((cbk.template i side room).cell k).angle pt)
                  ∀ q : StressCoordinateModel n, c_intr * ‖q‖ ^ 2 ≤ intrCokernelQuad j₀ w.2.1 ξ (((cbk.template i side room).cell k).left pt) q :=
  abstract_family_halfRadius_cokernel_and_box_bounds
    (m := inv.beforePulse) (h := qFrame) (N := 2 * n - 1)
    (A := HeldChartMark (E n) (n / 20) × StressCoordinateModel n)
    (S := StressCoordinateModel n)
    hDimS
    (f := f) (names := names)
    (B := fun idx => nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
      (originalCutoffBody atlas chart idx))
    (mat := fun idx w => (extChartAt 𝓘(ℝ, E n) (chart idx)).symm w.1.1)
    (j := j₀) (met := registeredStressCoordinateMetric n)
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

end CbkCokernelAggregation

end CriticalEmbedding.Feedback.Neon2MainCbkAggregate
