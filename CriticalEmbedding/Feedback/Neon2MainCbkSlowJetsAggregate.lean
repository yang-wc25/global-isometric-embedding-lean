import CriticalEmbedding.Feedback.PositiveProjectionPrice
import CriticalEmbedding.Feedback.RadialSamplingPrice
import CriticalEmbedding.Coefficients.NativeMeasuredFrozenTemplates
import CriticalEmbedding.Feedback.Neon2MainCellSlowJets

/-!
# Finite `cbk` Half-Radius Pullback Slow-Jets Aggregation (`Neon2MainCbkSlowJetsAggregate`)

Aggregates `Neon2MainCellSlowJets.cell_halfRadius_pullback_slow_jets` across
`cbk : OriginalTerminalTemplates` and `dim ≤ dimMax` via a fully abstract finite-family helper
(`abstract_family_halfRadius_pullback_slow_jets`) that strips out all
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
open CriticalEmbedding.Feedback.Neon2MainCellSlowJets

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}

section CbkSlowJetsAggregation

private theorem finite_two_upper_bounds {Idx : Type*} [Fintype Idx]
    (P : Idx → ℝ → ℝ → Prop)
    (hmono : ∀ idx a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → P idx a₁ b₁ → P idx a₂ b₂)
    (hEach : ∀ idx : Idx, ∃ a b : ℝ, 1 ≤ a ∧ 0 ≤ b ∧ P idx a b) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧ ∀ idx : Idx, P idx A B := by
  classical
  choose a b ha hb hP using hEach
  refine ⟨max 1 (∑ u : Idx, a u), ∑ u : Idx, b u, le_max_left 1 _,
    Finset.sum_nonneg fun u _ => hb u, fun idx =>
      hmono idx (a idx) _ (b idx) _
        ((Finset.single_le_sum (fun u _ => zero_le_one.trans (ha u)) (Finset.mem_univ idx)).trans
          (le_max_right 1 _))
        (Finset.single_le_sum (fun u _ => hb u) (Finset.mem_univ idx)) (hP idx)⟩

universe uM uL

private theorem abstract_family_halfRadius_pullback_slow_jets
    {n m h N : ℕ} {M : Type uM} {L : Type uL} {A : Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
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
    (compact : ∀ d, IsCompact (L_body d))
    (Q_quad dimMax : ℕ) (R_row₂ C_ratio : ℝ) (hR : 0 ≤ R_row₂) (hC : 0 ≤ C_ratio) :
    ∃ L_hx L_slow : ℝ, 1 ≤ L_hx ∧ 0 ≤ L_slow ∧
      ∀ (dim : ℕ), dim ≤ dimMax →
      ∀ (i : L) (side : Bool) (room : rooms i side) (k : (tmpl i side room).centers),
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E h), z_anc ∈ (tmpl i side room).window k →
        ∀ (stem : (A × ((E h) →L[ℝ] (E h)))) (O_big : Set (E n)) (opObig : IsOpen O_big)
          (b w_big : Pos) (hbw : (b : ℝ) ≤ (w_big : ℝ))
          (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
          (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
          (row : E n → (S →L[ℝ] (E h))) (hRowSm : ContDiffOn ℝ ∞ row O_big)
          (hRowJet : WeightedJetBound Q_quad w_big O_big row R_row₂)
          (hRowDerivJet : WeightedJetBound Q_quad w_big O_big (fderiv ℝ row) R_row₂)
          (hInTube : ∀ x ∈ O_big, dist (stem, (row x, fderiv ℝ row x)) ((fun q : (A × ((E h) →L[ℝ] (E h))) => (q, (outputOrbitShape (room.val.shape (packet i)) q,
               outputOrbitJet (room.val.jet (angular i)) q))) z_anc.val) ≤ r / 2)
          (c₀ : E n) (Ω_u : Set (E n × EuclideanSpace ℝ (Fin dim))) (opΩu : IsOpen Ω_u)
          (hMaps : MapsTo (fun q : E n × EuclideanSpace ℝ (Fin dim) => c₀ + (b : ℝ) • q.1) Ω_u O_big)
          (s₀ : NativeMarkSource 96 ((tmpl i side room).cell k).d) (L_s : EuclideanSpace ℝ (Fin dim) →L[ℝ] NativeMarkSource 96 ((tmpl i side room).cell k).d)
          (α₀ : ℝ) (L_α : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ)
          (hLsNorm : ‖L_s‖ ≤ C_ratio * gap) (hLαNorm : ‖L_α‖ ≤ C_ratio * gap)
          (hShiftMem : ∀ q ∈ Ω_u, s₀ + L_s q.2 ∈ (show Set (NativeMarkSource 96 ((tmpl i side room).cell k).d) from (fun p : ℝ × NativeMarkSource 96 ((tmpl i side room).cell k).d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ L_body ((tmpl i side room).cell k).d)))
          (hαMem : ∀ q ∈ Ω_u, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)),
          let pt (q : E n × EuclideanSpace ℝ (Fin dim)) :=
            let wq : ((A × ((E h) →L[ℝ] (E h))) × ((S →L[ℝ] (E h)) × (E n →L[ℝ] S →L[ℝ] (E h)))) := (stem, (row (c₀ + (b : ℝ) • q.1), fderiv ℝ row (c₀ + (b : ℝ) • q.1)))
            (wq, ((tmpl i side room).cell k).sectionPoint wq + (s₀ + L_s q.2))
          let H_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • ((tmpl i side room).cell k).hessian (pt q)
          let ξ_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • ((tmpl i side room).source k.val).chart (1, ((tmpl i side room).cell k).angle (pt q))
          let hx_q (q : E n × EuclideanSpace ℝ (Fin dim)) : HessVec n × StrongDual ℝ (E n) :=
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
          (ContDiffOn ℝ ∞ hx_q Ω_u ∧ JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u hx_q L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => ((tmpl i side room).cell k).right (pt q) a) Ω_u ∧
            JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => ((tmpl i side room).cell k).right (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => ((tmpl i side room).cell k).right (pt q') a) q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => ((tmpl i side room).cell k).left (pt q) a) Ω_u ∧
            JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => ((tmpl i side room).cell k).left (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => ((tmpl i side room).cell k).left (pt q') a) q‖ ≤ L_slow * gap) := by
  classical
  let Out := E h
  let Stem := A × (Out →L[ℝ] Out)
  let Raw := Stem × ((S →L[ℝ] Out) × (E n →L[ℝ] S →L[ℝ] Out))
  let Idx := Fin (dimMax + 1) × Σ (i : L) (side : Bool) (room : rooms i side), (tmpl i side room).centers
  let P_pred : Idx → ℝ → ℝ → Prop := fun idx L_hx L_slow =>
    let dim := idx.1.val
    let i := idx.2.1; let side := idx.2.2.1; let room := idx.2.2.2.1; let k := idx.2.2.2.2
    let T := tmpl i side room
    let cell := T.cell k
    let src := T.source k.val
    let K_shift : Set (NativeMarkSource 96 cell.d) :=
      (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ L_body cell.d)
    let nominal : Stem → Raw := fun q =>
      (q, (outputOrbitShape (room.val.shape (packet i)) q,
           outputOrbitJet (room.val.jet (angular i)) q))
    ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
    ∀ (stem : Stem) (O_big : Set (E n)) (opObig : IsOpen O_big)
      (b w_big : Pos) (hbw : (b : ℝ) ≤ (w_big : ℝ))
      (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
      (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
      (row : E n → (S →L[ℝ] Out)) (hRowSm : ContDiffOn ℝ ∞ row O_big)
      (hRowJet : WeightedJetBound Q_quad w_big O_big row R_row₂)
      (hRowDerivJet : WeightedJetBound Q_quad w_big O_big (fderiv ℝ row) R_row₂)
      (hInTube : ∀ x ∈ O_big, dist (stem, (row x, fderiv ℝ row x)) (nominal z_anc.val) ≤ r / 2)
      (c₀ : E n) (Ω_u : Set (E n × EuclideanSpace ℝ (Fin dim))) (opΩu : IsOpen Ω_u)
      (hMaps : MapsTo (fun q : E n × EuclideanSpace ℝ (Fin dim) => c₀ + (b : ℝ) • q.1) Ω_u O_big)
      (s₀ : NativeMarkSource 96 cell.d) (L_s : EuclideanSpace ℝ (Fin dim) →L[ℝ] NativeMarkSource 96 cell.d)
      (α₀ : ℝ) (L_α : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ)
      (hLsNorm : ‖L_s‖ ≤ C_ratio * gap) (hLαNorm : ‖L_α‖ ≤ C_ratio * gap)
      (hShiftMem : ∀ q ∈ Ω_u, s₀ + L_s q.2 ∈ K_shift)
      (hαMem : ∀ q ∈ Ω_u, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)),
      let pt (q : E n × EuclideanSpace ℝ (Fin dim)) :=
        let wq : Raw := (stem, (row (c₀ + (b : ℝ) • q.1), fderiv ℝ row (c₀ + (b : ℝ) • q.1)))
        (wq, cell.sectionPoint wq + (s₀ + L_s q.2))
      let H_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • cell.hessian (pt q)
      let ξ_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • src.chart (1, cell.angle (pt q))
      let hx_q (q : E n × EuclideanSpace ℝ (Fin dim)) : HessVec n × StrongDual ℝ (E n) :=
        (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
      (ContDiffOn ℝ ∞ hx_q Ω_u ∧ JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u hx_q L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.right (pt q) a) Ω_u ∧
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.right (pt q) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.right (pt q') a) q‖ ≤ L_slow * gap) ∧
      (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => cell.left (pt q) a) Ω_u ∧
        JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => cell.left (pt q) a) L_hx ∧
        ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => cell.left (pt q') a) q‖ ≤ L_slow * gap)
  have hMono : ∀ idx a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → P_pred idx a₁ b₁ → P_pred idx a₂ b₂ := by
    intro idx a₁ a₂ b₁ b₂ ha hb hP z_anc hz stem O_big opObig b w_big hbw gap hgap hgap1 hRatioGap
      row hRowSm hRowJet hRowDerivJet hInTube c₀ Ω_u opΩu hMaps s₀ L_s α₀ L_α hLsNorm hLαNorm
      hShiftMem hαMem
    have bounds := hP z_anc hz stem O_big opObig b w_big hbw gap hgap hgap1 hRatioGap
      row hRowSm hRowJet hRowDerivJet hInTube c₀ Ω_u opΩu hMaps s₀ L_s α₀ L_α hLsNorm hLαNorm
      hShiftMem hαMem
    have hBr := bounds.2.1
    have hLl := bounds.2.2
    exact ⟨⟨bounds.1.1, CriticalEmbedding.Feedback.Neon2TransportMenuJets.jetBudget_increase bounds.1.2.1 ha, fun r' hr1 hrQ q hq =>
        (bounds.1.2.2 r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right hb hgap.le)⟩,
      fun a => ⟨(hBr a).1, CriticalEmbedding.Feedback.Neon2TransportMenuJets.jetBudget_increase (hBr a).2.1 ha, fun r' hr1 hrQ q hq =>
        ((hBr a).2.2 r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right hb hgap.le)⟩,
      fun a => ⟨(hLl a).1, CriticalEmbedding.Feedback.Neon2TransportMenuJets.jetBudget_increase (hLl a).2.1 ha, fun r' hr1 hrQ q hq =>
        ((hLl a).2.2 r' hr1 hrQ q hq).trans (mul_le_mul_of_nonneg_right hb hgap.le)⟩⟩
  have hEach : ∀ idx : Idx, ∃ a b : ℝ, 1 ≤ a ∧ 0 ≤ b ∧ P_pred idx a b := by
    intro idx
    exact cell_halfRadius_pullback_slow_jets (tmpl idx.2.1 idx.2.2.1 idx.2.2.2.1)
      (cp idx.2.1) (ca idx.2.1) (fun _ d => compact d)
      idx.2.2.2.2 Q_quad R_row₂ C_ratio hR hC (EuclideanSpace ℝ (Fin idx.1.val))
  have hx := finite_two_upper_bounds P_pred hMono hEach
  have slow := hx.choose_spec
  have laws := slow.choose_spec
  exact ⟨hx.choose, slow.choose, laws.1, laws.2.1, fun dim hdim i side room k =>
    laws.2.2 ⟨⟨dim, Nat.lt_succ_of_le hdim⟩, ⟨i, side, room, k⟩⟩⟩

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

set_option backward.isDefEq.respectTransparency true in
/-- Finite `cbk × Fin (dimMax + 1)` aggregation of `Neon2MainCellSlowJets.cell_halfRadius_pullback_slow_jets`. -/
theorem cbk_halfRadius_pullback_slow_jets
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
        B parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)))
    (Q_quad dimMax : ℕ) (R_row₂ C_ratio : ℝ) (hR : 0 ≤ R_row₂) (hC : 0 ≤ C_ratio) :
    ∃ L_hx L_slow : ℝ, 1 ≤ L_hx ∧ 0 ≤ L_slow ∧
      ∀ (dim : ℕ), dim ≤ dimMax →
      ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E qFrame), z_anc ∈ (cbk.template i side room).window k →
        ∀ (stem : ((HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame)))) (O_big : Set (E n)) (opObig : IsOpen O_big)
          (b w_big : Pos) (hbw : (b : ℝ) ≤ (w_big : ℝ))
          (gap : ℝ) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
          (hRatioGap : (b : ℝ) / (w_big : ℝ) ≤ C_ratio * gap)
          (row : E n → (StressCoordinateModel n →L[ℝ] (E qFrame))) (hRowSm : ContDiffOn ℝ ∞ row O_big)
          (hRowJet : WeightedJetBound Q_quad w_big O_big row R_row₂)
          (hRowDerivJet : WeightedJetBound Q_quad w_big O_big (fderiv ℝ row) R_row₂)
          (hInTube : ∀ x ∈ O_big, dist (stem, (row x, fderiv ℝ row x)) ((fun q : ((HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame))) => (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))) z_anc.val) ≤ r / 2)
          (c₀ : E n) (Ω_u : Set (E n × EuclideanSpace ℝ (Fin dim))) (opΩu : IsOpen Ω_u)
          (hMaps : MapsTo (fun q : E n × EuclideanSpace ℝ (Fin dim) => c₀ + (b : ℝ) • q.1) Ω_u O_big)
          (s₀ : NativeMarkSource 96 ((cbk.template i side room).cell k).d) (L_s : EuclideanSpace ℝ (Fin dim) →L[ℝ] NativeMarkSource 96 ((cbk.template i side room).cell k).d)
          (α₀ : ℝ) (L_α : EuclideanSpace ℝ (Fin dim) →L[ℝ] ℝ)
          (hLsNorm : ‖L_s‖ ≤ C_ratio * gap) (hLαNorm : ‖L_α‖ ≤ C_ratio * gap)
          (hShiftMem : ∀ q ∈ Ω_u, s₀ + L_s q.2 ∈ (show Set (NativeMarkSource 96 ((cbk.template i side room).cell k).d) from (fun p : ℝ × NativeMarkSource 96 ((cbk.template i side room).cell k).d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall ((cbk.template i side room).cell k).d)))
          (hαMem : ∀ q ∈ Ω_u, α₀ + L_α q.2 ∈ Icc (1 : ℝ) (1 + r / 2)),
          let pt (q : E n × EuclideanSpace ℝ (Fin dim)) :=
            let wq : (((HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame))) × ((StressCoordinateModel n →L[ℝ] (E qFrame)) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] (E qFrame)))) := (stem, (row (c₀ + (b : ℝ) • q.1), fderiv ℝ row (c₀ + (b : ℝ) • q.1)))
            (wq, ((cbk.template i side room).cell k).sectionPoint wq + (s₀ + L_s q.2))
          let H_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • ((cbk.template i side room).cell k).hessian (pt q)
          let ξ_q (q : E n × EuclideanSpace ℝ (Fin dim)) := (α₀ + L_α q.2) • ((cbk.template i side room).source k.val).chart (1, ((cbk.template i side room).cell k).angle (pt q))
          let hx_q (q : E n × EuclideanSpace ℝ (Fin dim)) : HessVec n × StrongDual ℝ (E n) :=
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H_q q rc.1 rc.2), ξ_q q)
          (ContDiffOn ℝ ∞ hx_q Ω_u ∧ JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u hx_q L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' hx_q q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => ((cbk.template i side room).cell k).right (pt q) a) Ω_u ∧
            JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => ((cbk.template i side room).cell k).right (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => ((cbk.template i side room).cell k).right (pt q') a) q‖ ≤ L_slow * gap) ∧
          (∀ a : Fin 2, ContDiffOn ℝ ∞ (fun q => ((cbk.template i side room).cell k).left (pt q) a) Ω_u ∧
            JetBudget Q_quad ⟨1, one_pos⟩ Ω_u Ω_u (fun q => ((cbk.template i side room).cell k).left (pt q) a) L_hx ∧
            ∀ r', 1 ≤ r' → r' ≤ Q_quad → ∀ q ∈ Ω_u, ‖iteratedFDeriv ℝ r' (fun q' => ((cbk.template i side room).cell k).left (pt q') a) q‖ ≤ L_slow * gap) :=
  abstract_family_halfRadius_pullback_slow_jets
    (m := inv.beforePulse) (h := qFrame) (N := 2 * n - 1)
    (A := HeldChartMark (E n) (n / 20) × StressCoordinateModel n)
    (S := StressCoordinateModel n)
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
    Q_quad dimMax R_row₂ C_ratio hR hC

end CbkSlowJetsAggregation

end CriticalEmbedding.Feedback.Neon2MainCbkAggregate
