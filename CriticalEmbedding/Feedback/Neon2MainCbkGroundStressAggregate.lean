import CriticalEmbedding.Feedback.PositiveProjectionPrice
import CriticalEmbedding.Feedback.RadialSamplingPrice
import CriticalEmbedding.Coefficients.NativeMeasuredFrozenTemplates
import CriticalEmbedding.Feedback.Neon2MainCellSlowJets

/-!
# Finite `cbk` Half-Radius Ground-Stress Column Aggregation (`Neon2MainCbkGroundStressAggregate`)

Aggregates `Neon2MainCellSlowJets.cell_halfRadius_groundStress_lip_and_jets` across
`cbk : OriginalTerminalTemplates` via a fully abstract finite-family helper
(`abstract_family_halfRadius_groundStress_lip_and_jets`) that strips out all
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

section CbkGroundStressAggregation

private theorem finite_two_nonneg_bounds {Idx : Type*} [Fintype Idx]
    (P : Idx → ℝ → ℝ → Prop)
    (hmono : ∀ idx a₁ a₂ b₁ b₂, 0 ≤ a₁ → 0 ≤ b₁ → a₁ ≤ a₂ → b₁ ≤ b₂ → P idx a₁ b₁ → P idx a₂ b₂)
    (hEach : ∀ idx : Idx, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ P idx a b) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ idx : Idx, P idx A B := by
  classical
  choose a b ha hb hP using hEach
  refine ⟨∑ u : Idx, a u, ∑ u : Idx, b u,
    Finset.sum_nonneg fun u _ => ha u,
    Finset.sum_nonneg fun u _ => hb u,
    fun idx =>
      hmono idx (a idx) _ (b idx) _ (ha idx) (hb idx)
        (Finset.single_le_sum (fun u _ => ha u) (Finset.mem_univ idx))
        (Finset.single_le_sum (fun u _ => hb u) (Finset.mem_univ idx)) (hP idx)⟩

universe uM uL

private theorem abstract_family_halfRadius_groundStress_lip_and_jets
    {n m h N : ℕ} {M : Type uM} {L : Type uL} {A : Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {f : M → E N} {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {B : L → Set A} {mat : L → A → M}
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    (hmet_pos : ∀ w : S, w ≠ 0 → 0 < met w w)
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
    (I_row R_row₂ : ℝ) (hI : 0 ≤ I_row) (hR : 0 ≤ R_row₂) (N_ord : ℕ) :
    ∃ C_osc B_raw_col : ℝ, 0 ≤ C_osc ∧ 0 ≤ B_raw_col ∧
      ∀ (i : L) (side : Bool) (room : rooms i side) (k : (tmpl i side room).centers),



        let K_shift : Set (NativeMarkSource 96 ((tmpl i side room).cell k).d) :=
          (fun p : ℝ × NativeMarkSource 96 ((tmpl i side room).cell k).d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ L_body ((tmpl i side room).cell k).d)
        let nominal : (A × ((E h) →L[ℝ] (E h))) → ((A × ((E h) →L[ℝ] (E h))) × ((S →L[ℝ] (E h)) × (E n →L[ℝ] S →L[ℝ] (E h)))) := fun q =>
          (q, (outputOrbitShape (room.val.shape (packet i)) q,
               outputOrbitJet (room.val.jet (angular i)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E h), z_anc ∈ (tmpl i side room).window k →
          ∀ w : ((A × ((E h) →L[ℝ] (E h))) × ((S →L[ℝ] (E h)) × (E n →L[ℝ] S →L[ℝ] (E h)))), dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : (E h) →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E h) ∧ ‖R_inv‖ ≤ I_row) →
            ∀ F_fr : (E h) →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
            ∀ sh₁ ∈ K_shift, ∀ sh₂ ∈ K_shift, ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
              let p₁ := (w, ((tmpl i side room).cell k).sectionPoint w + sh₁)
              let p₂ := (w, ((tmpl i side room).cell k).sectionPoint w + sh₂)
              ‖rawGroundColumn j met F_fr w.2.1 (α₁ • ((tmpl i side room).source k.val).chart (1, ((tmpl i side room).cell k).angle p₁)) (((tmpl i side room).cell k).right p₁) (α₁ • ((tmpl i side room).cell k).hessian p₁) -
               rawGroundColumn j met F_fr w.2.1 (α₂ • ((tmpl i side room).source k.val).chart (1, ((tmpl i side room).cell k).angle p₂)) (((tmpl i side room).cell k).right p₂) (α₂ • ((tmpl i side room).cell k).hessian p₂)‖ ≤
                C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E h), z_anc ∈ (tmpl i side room).window k →
          ∀ (stem : (A × ((E h) →L[ℝ] (E h)))) (O : Set (E n)) (opO : IsOpen O) (w_big : Pos)
            (row : E n → (S →L[ℝ] (E h))) (frame : E n → ((E h) →L[ℝ] E (criticalDim n)))
            (hRowSm : ContDiffOn ℝ ∞ row O) (hFrSm : ContDiffOn ℝ ∞ frame O)
            (hRowJet : WeightedJetBound N_ord w_big O row R_row₂)
            (hRowDerivJet : WeightedJetBound N_ord w_big O (fderiv ℝ row) R_row₂)
            (hFrJet : WeightedJetBound N_ord w_big O frame 2)
            (hInTube : ∀ x ∈ O, dist (stem, (row x, fderiv ℝ row x)) (nominal z_anc.val) ≤ r / 2)
            (hInv : ∀ x ∈ O, ∃ R_inv : (E h) →L[ℝ] S, (row x).comp R_inv = ContinuousLinearMap.id ℝ (E h) ∧ ‖R_inv‖ ≤ I_row),
            let colAt (sh : NativeMarkSource 96 ((tmpl i side room).cell k).d) (α : ℝ) (x : E n) : StrongDual ℝ S :=
              let wx : ((A × ((E h) →L[ℝ] (E h))) × ((S →L[ℝ] (E h)) × (E n →L[ℝ] S →L[ℝ] (E h)))) := (stem, (row x, fderiv ℝ row x))
              let px := (wx, ((tmpl i side room).cell k).sectionPoint wx + sh)
              rawGroundColumn j met (frame x) (row x) (α • ((tmpl i side room).source k.val).chart (1, ((tmpl i side room).cell k).angle px)) (((tmpl i side room).cell k).right px) (α • ((tmpl i side room).cell k).hessian px)
            (∃ W_j : Set ((NativeMarkSource 96 ((tmpl i side room).cell k).d × ℝ) × E n),
              IsOpen W_j ∧ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ O ⊆ W_j ∧
              ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 ((tmpl i side room).cell k).d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
            ∀ sh ∈ K_shift, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ContDiffOn ℝ ∞ (colAt sh α) O ∧ WeightedJetBound N_ord w_big O (colAt sh α) B_raw_col) := by
  classical
  let Out := E h
  let Stem := A × (Out →L[ℝ] Out)
  let Raw := Stem × ((S →L[ℝ] Out) × (E n →L[ℝ] S →L[ℝ] Out))
  let Idx := Σ (i : L) (side : Bool) (room : rooms i side), (tmpl i side room).centers
  let P_pred : Idx → ℝ → ℝ → Prop := fun idx C_osc B_raw_col =>
    let i := idx.1; let side := idx.2.1; let room := idx.2.2.1; let k := idx.2.2.2
    let T := tmpl i side room
    let cell := T.cell k
    let src := T.source k.val
    let K_shift : Set (NativeMarkSource 96 cell.d) :=
      (fun p : ℝ × NativeMarkSource 96 cell.d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ L_body cell.d)
    let nominal : Stem → Raw := fun q =>
      (q, (outputOrbitShape (room.val.shape (packet i)) q,
           outputOrbitJet (room.val.jet (angular i)) q))
    (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ w : Raw, dist w (nominal z_anc.val) ≤ r / 2 →
        (∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
        ∀ F_fr : Out →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
        ∀ sh₁ ∈ K_shift, ∀ sh₂ ∈ K_shift, ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
          let p₁ := (w, cell.sectionPoint w + sh₁)
          let p₂ := (w, cell.sectionPoint w + sh₂)
          ‖rawGroundColumn j met F_fr w.2.1 (α₁ • src.chart (1, cell.angle p₁)) (cell.right p₁) (α₁ • cell.hessian p₁) -
           rawGroundColumn j met F_fr w.2.1 (α₂ • src.chart (1, cell.angle p₂)) (cell.right p₂) (α₂ • cell.hessian p₂)‖ ≤
            C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
    (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
      ∀ (stem : Stem) (O : Set (E n)) (opO : IsOpen O) (w_big : Pos)
        (row : E n → (S →L[ℝ] Out)) (frame : E n → (Out →L[ℝ] E (criticalDim n)))
        (hRowSm : ContDiffOn ℝ ∞ row O) (hFrSm : ContDiffOn ℝ ∞ frame O)
        (hRowJet : WeightedJetBound N_ord w_big O row R_row₂)
        (hRowDerivJet : WeightedJetBound N_ord w_big O (fderiv ℝ row) R_row₂)
        (hFrJet : WeightedJetBound N_ord w_big O frame 2)
        (hInTube : ∀ x ∈ O, dist (stem, (row x, fderiv ℝ row x)) (nominal z_anc.val) ≤ r / 2)
        (hInv : ∀ x ∈ O, ∃ R_inv : Out →L[ℝ] S, (row x).comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row),
        let colAt (sh : NativeMarkSource 96 cell.d) (α : ℝ) (x : E n) : StrongDual ℝ S :=
          let wx : Raw := (stem, (row x, fderiv ℝ row x))
          let px := (wx, cell.sectionPoint wx + sh)
          rawGroundColumn j met (frame x) (row x) (α • src.chart (1, cell.angle px)) (cell.right px) (α • cell.hessian px)
        (∃ W_j : Set ((NativeMarkSource 96 cell.d × ℝ) × E n),
          IsOpen W_j ∧ (K_shift ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ O ⊆ W_j ∧
          ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 cell.d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
        ∀ sh ∈ K_shift, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
          ContDiffOn ℝ ∞ (colAt sh α) O ∧ WeightedJetBound N_ord w_big O (colAt sh α) B_raw_col)
  have hMono : ∀ idx a₁ a₂ b₁ b₂, 0 ≤ a₁ → 0 ≤ b₁ → a₁ ≤ a₂ → b₁ ≤ b₂ → P_pred idx a₁ b₁ → P_pred idx a₂ b₂ := by
    intro idx a₁ a₂ b₁ b₂ _ hb₁ ha hb hP
    refine ⟨fun z_anc hz w hw hinv F_fr hFr sh₁ hsh₁ sh₂ hsh₂ α₁ hα₁ α₂ hα₂ =>
        (hP.1 z_anc hz w hw hinv F_fr hFr sh₁ hsh₁ sh₂ hsh₂ α₁ hα₁ α₂ hα₂).trans
          (mul_le_mul_of_nonneg_right ha (add_nonneg dist_nonneg (abs_nonneg _))),
      fun z_anc hz stem O opO w_big row frame hRowSm hFrSm hRowJet hRowDerivJet hFrJet hInTube hInv => ?_⟩
    have bounds := hP.2 z_anc hz stem O opO w_big row frame hRowSm hFrSm
      hRowJet hRowDerivJet hFrJet hInTube hInv
    refine ⟨bounds.1, fun sh hsh α hα => ?_⟩
    have pt := bounds.2 sh hsh α hα
    exact ⟨pt.1, hb₁.trans hb, fun j' hj' x hx => (pt.2.2 j' hj' x hx).trans hb⟩
  have hEach : ∀ idx : Idx, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ P_pred idx a b := by
    intro idx
    exact cell_halfRadius_groundStress_lip_and_jets hmet_pos
      (tmpl idx.1 idx.2.1 idx.2.2.1) (cp idx.1) (ca idx.1)
      (fun _ d => compact d) idx.2.2.2 I_row R_row₂ hI hR N_ord
  have osc := finite_two_nonneg_bounds P_pred hMono hEach
  have col := osc.choose_spec
  have laws := col.choose_spec
  refine ⟨osc.choose, col.choose, laws.1, laws.2.1, ?_⟩
  intro i side room k
  exact laws.2.2 (⟨i, side, room, k⟩ : Idx)

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody

set_option backward.isDefEq.respectTransparency true in
/-- Finite `cbk` aggregation of `Neon2MainCellSlowJets.cell_halfRadius_groundStress_lip_and_jets`. -/
theorem cbk_halfRadius_groundStress_lip_and_jets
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
    (I_row R_row₂ : ℝ) (hI : 0 ≤ I_row) (hR : 0 ≤ R_row₂) (N_ord : ℕ) :
    ∃ C_osc B_raw_col : ℝ, 0 ≤ C_osc ∧ 0 ≤ B_raw_col ∧
      ∀ (i : L) (side : Bool) (room : cbk.rooms i side) (k : (cbk.template i side room).centers),
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E qFrame), z_anc ∈ (cbk.template i side room).window k →
          ∀ w : (((HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame))) × ((StressCoordinateModel n →L[ℝ] (E qFrame)) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] (E qFrame)))), dist w ((fun q : ((HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame))) => (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))) z_anc.val) ≤ r / 2 →
            (∃ R_inv : (E qFrame) →L[ℝ] StressCoordinateModel n, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E qFrame) ∧ ‖R_inv‖ ≤ I_row) →
            ∀ F_fr : (E qFrame) →L[ℝ] E (criticalDim n), ‖F_fr‖ ≤ 2 →
            ∀ sh₁ ∈ (show Set (NativeMarkSource 96 ((cbk.template i side room).cell k).d) from (fun p : ℝ × NativeMarkSource 96 ((cbk.template i side room).cell k).d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall ((cbk.template i side room).cell k).d)), ∀ sh₂ ∈ (show Set (NativeMarkSource 96 ((cbk.template i side room).cell k).d) from (fun p : ℝ × NativeMarkSource 96 ((cbk.template i side room).cell k).d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall ((cbk.template i side room).cell k).d)), ∀ α₁ ∈ Icc (1 : ℝ) (1 + r / 2), ∀ α₂ ∈ Icc (1 : ℝ) (1 + r / 2),
              let p₁ := (w, ((cbk.template i side room).cell k).sectionPoint w + sh₁)
              let p₂ := (w, ((cbk.template i side room).cell k).sectionPoint w + sh₂)
              ‖rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w.2.1 (α₁ • ((cbk.template i side room).source k.val).chart (1, ((cbk.template i side room).cell k).angle p₁)) (((cbk.template i side room).cell k).right p₁) (α₁ • ((cbk.template i side room).cell k).hessian p₁) -
               rawGroundColumn j₀ (registeredStressCoordinateMetric n) F_fr w.2.1 (α₂ • ((cbk.template i side room).source k.val).chart (1, ((cbk.template i side room).cell k).angle p₂)) (((cbk.template i side room).cell k).right p₂) (α₂ • ((cbk.template i side room).cell k).hessian p₂)‖ ≤
                C_osc * (dist sh₁ sh₂ + |α₁ - α₂|)) ∧
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E qFrame), z_anc ∈ (cbk.template i side room).window k →
          ∀ (stem : ((HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame)))) (O : Set (E n)) (opO : IsOpen O) (w_big : Pos)
            (row : E n → (StressCoordinateModel n →L[ℝ] (E qFrame))) (frame : E n → ((E qFrame) →L[ℝ] E (criticalDim n)))
            (hRowSm : ContDiffOn ℝ ∞ row O) (hFrSm : ContDiffOn ℝ ∞ frame O)
            (hRowJet : WeightedJetBound N_ord w_big O row R_row₂)
            (hRowDerivJet : WeightedJetBound N_ord w_big O (fderiv ℝ row) R_row₂)
            (hFrJet : WeightedJetBound N_ord w_big O frame 2)
            (hInTube : ∀ x ∈ O, dist (stem, (row x, fderiv ℝ row x)) ((fun q : ((HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame))) => (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))) z_anc.val) ≤ r / 2)
            (hInv : ∀ x ∈ O, ∃ R_inv : (E qFrame) →L[ℝ] StressCoordinateModel n, (row x).comp R_inv = ContinuousLinearMap.id ℝ (E qFrame) ∧ ‖R_inv‖ ≤ I_row),
            let colAt (sh : NativeMarkSource 96 ((cbk.template i side room).cell k).d) (α : ℝ) (x : E n) : StrongDual ℝ (StressCoordinateModel n) :=
              let wx : (((HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × ((E qFrame) →L[ℝ] (E qFrame))) × ((StressCoordinateModel n →L[ℝ] (E qFrame)) × (E n →L[ℝ] StressCoordinateModel n →L[ℝ] (E qFrame)))) := (stem, (row x, fderiv ℝ row x))
              let px := (wx, ((cbk.template i side room).cell k).sectionPoint wx + sh)
              rawGroundColumn j₀ (registeredStressCoordinateMetric n) (frame x) (row x) (α • ((cbk.template i side room).source k.val).chart (1, ((cbk.template i side room).cell k).angle px)) (((cbk.template i side room).cell k).right px) (α • ((cbk.template i side room).cell k).hessian px)
            (∃ W_j : Set ((NativeMarkSource 96 ((cbk.template i side room).cell k).d × ℝ) × E n),
              IsOpen W_j ∧ ((show Set (NativeMarkSource 96 ((cbk.template i side room).cell k).d) from (fun p : ℝ × NativeMarkSource 96 ((cbk.template i side room).cell k).d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall ((cbk.template i side room).cell k).d)) ×ˢ Icc (1 : ℝ) (1 + r / 2)) ×ˢ O ⊆ W_j ∧
              ContDiffOn ℝ ∞ (fun q : (NativeMarkSource 96 ((cbk.template i side room).cell k).d × ℝ) × E n => colAt q.1.1 q.1.2 q.2) W_j) ∧
            ∀ sh ∈ (show Set (NativeMarkSource 96 ((cbk.template i side room).cell k).d) from (fun p : ℝ × NativeMarkSource 96 ((cbk.template i side room).cell k).d => p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ nativeSamplingUnitBall ((cbk.template i side room).cell k).d)), ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ContDiffOn ℝ ∞ (colAt sh α) O ∧ WeightedJetBound N_ord w_big O (colAt sh α) B_raw_col) :=
  abstract_family_halfRadius_groundStress_lip_and_jets
    (m := inv.beforePulse) (h := qFrame) (N := 2 * n - 1)
    (A := HeldChartMark (E n) (n / 20) × StressCoordinateModel n)
    (S := StressCoordinateModel n)
    (f := f) (names := names)
    (B := fun idx => nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
      (originalCutoffBody atlas chart idx))
    (mat := fun idx w => (extChartAt 𝓘(ℝ, E n) (chart idx)).symm w.1.1)
    (j := j₀) (met := registeredStressCoordinateMetric n)
    (registeredStressCoordinateMetric_positive n)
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
    I_row R_row₂ hI hR N_ord

end CbkGroundStressAggregation

end CriticalEmbedding.Feedback.Neon2MainCbkAggregate
