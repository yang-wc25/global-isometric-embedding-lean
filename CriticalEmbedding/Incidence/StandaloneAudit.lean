import CriticalEmbedding.Incidence.PulseReservation
import CriticalEmbedding.Incidence.IncidenceCover
import CriticalEmbedding.Incidence.ManifoldSiteCover
import CriticalEmbedding.Incidence.BoundaryConsistency
import CriticalEmbedding.Incidence.GoodCopyPartition
import CriticalEmbedding.Incidence.AlgebraLemmas
import CriticalEmbedding.Incidence.PairPayment
import CriticalEmbedding.Incidence.FlagSecondJets
import CriticalEmbedding.Incidence.SparseNull
import CriticalEmbedding.Incidence.SiteCutoffs
import CriticalEmbedding.Incidence.CommonCover
import CriticalEmbedding.Incidence.FiniteJetFamily
import CriticalEmbedding.Incidence.ShortNullReduction
import CriticalEmbedding.Incidence.CodeDistance
import CriticalEmbedding.Incidence.JointJetFamily
import CriticalEmbedding.Incidence.GoodCopyDerivative
import CriticalEmbedding.Incidence.NestedSelectors
import CriticalEmbedding.Incidence.OldGraphSparsity
import CriticalEmbedding.Incidence.OldRowSynthesis
import CriticalEmbedding.Incidence.MeasuringCoupling
import CriticalEmbedding.Incidence.ActualMasterRows
import CriticalEmbedding.Incidence.SiteCost

/-!
# Independent audit of the proved incidence leaves

Each axiom command below names a proved declaration. The imported modules are
the finite, topological and differential leaves, independent of the project entry point.
The examples exercise their empty and degenerate cases.
-/

set_option autoImplicit false

namespace CriticalEmbedding.Incidence

open Set
open scoped Manifold

-- PulseReservation
#print axioms skipPulseName_injective
#print axioms skipPulseName_ne_pulse
#print axioms exists_donor_allocation_avoiding_pulse
#print axioms donorCount_lt_of_quadratic_margin
#print axioms exists_donor_allocation_of_quadratic_margin

-- IncidenceCover
#print axioms exists_finite_buffered_ball_cover
#print axioms exists_finite_compact_cores
#print axioms exists_forbidden_family_radius
#print axioms exists_common_incidence_thickening
#print axioms exists_closed_buffers_preserving_intersections
#print axioms exists_incidence_thickening_preserving_cost
#print axioms exists_uniform_site_buffers

-- Inspect the private radius helper under the compiler's module-qualified name.
open Lean Lean.Elab.Command in
run_cmd do
  let helper := mkPrivateNameCore `CriticalEmbedding.Incidence.IncidenceCover
    `CriticalEmbedding.Incidence.exists_common_radius
  elabCommand (← `(#print axioms $(mkIdent helper)))

-- ManifoldSiteCover
#print axioms exists_material_incidence_buffers
#print axioms exists_material_buffers_preserving_all_incidence

-- BoundaryConsistency
#print axioms cutoff_mvfderiv_eq_zero
#print axioms cutoff_rewrite_first_jet_at_zero
#print axioms cutoff_rewrite_first_jet_on_pattern
#print axioms cutoff_rewrite_first_jet_variation
#print axioms cutoff_rewrite_realizes_first_variation

-- GoodCopyPartition
#print axioms partition_decomposes_supported_coefficient
#print axioms partition_piece_smooth_supported
#print axioms exists_common_smooth_copy_partition
#print axioms copy_strength_on_piece_tsupport
#print axioms sum_copy_strength_eq

-- AlgebraLemmas
#print axioms Funded.fiveMoment_injective
#print axioms Funded.quintuple_payment
#print axioms Funded.triple_payment

-- PairPayment
#print axioms Funded.pair_payment_of_ne_zero

-- FlagSecondJets
#print axioms flagQuadratic_contDiff
#print axioms flagQuadratic_center
#print axioms flagQuadratic_hasFDerivAt
#print axioms flagQuadratic_hasHessian
#print axioms flagQuadratic_germ_twoJet
#print axioms flagQuadratic_recenter
#print axioms chartFlagVariation_contMDiff
#print axioms chartFlagVariation_tsupport
#print axioms chartFlagVariation_germ
#print axioms chartFlagVariation_realizes_twoJet
#print axioms chartFlagVariation_smul
#print axioms fixedFlagReading_realizes_twoJet
#print axioms exists_flagChartBump
#print axioms flagQuadratic_finiteDimensional
#print axioms exists_finite_flagPlateauCover

-- SparseNull
#print axioms Funded.symProduct_left_injective
#print axioms Funded.symProduct_eq_zero_iff
#print axioms Funded.congruence_symProduct
#print axioms Funded.evaluated_symProduct_eq_zero_iff
#print axioms Funded.symProduct_zero_column_iff
#print axioms Funded.semidefinite_congruence_zero_iff
#print axioms Funded.exists_symProduct_of_indefinite_rank_le_two
#print axioms Funded.exists_kernel_factor_of_indefinite_null

open Lean Lean.Elab.Command in
run_cmd do
  for userName in [`CriticalEmbedding.Incidence.Funded.symProduct_eq_half_outer, `CriticalEmbedding.Incidence.Funded.right_coord_zero_of_zero_column, `CriticalEmbedding.Incidence.Funded.symProduct_add_sub, `CriticalEmbedding.Incidence.Funded.covectorSquare_single] do
    let helper := mkPrivateNameCore `CriticalEmbedding.Incidence.SparseNull userName
    elabCommand (← `(#print axioms $(mkIdent helper)))

-- SiteCutoffs
#print axioms exists_smooth_site_cutoffs
#print axioms siteAmplitude_nonneg
#print axioms site_le_siteAmplitude
#print axioms exists_detectable_siteAmplitude
#print axioms siteAmplitude_contMDiff
#print axioms colored_site_tsupport_card_le

-- CommonCover
#print axioms exists_buffered_common_copy_data

-- FiniteJetFamily
#print axioms exists_subordinate_finiteJetAtlas
#print axioms finiteJetParameters_finite
#print axioms finiteJetField_contMDiff
#print axioms finiteJetField_oneChart
#print axioms finiteJetField_realizes_twoJets
#print axioms mvfderiv_eq_chart_first
#print axioms finiteJetField_realizes_firstJets
#print axioms finiteJetField_realizes_flag
#print axioms finiteJetField_positive_rewrite
#print axioms finiteJetField_parameter_line
#print axioms finiteJetField_firstJet_surjective
#print axioms finiteJetField_twoJets_at_every_point

-- ShortNullReduction
#print axioms Funded.range_le_supportedFirstKernel_of_semidefinite_null
#print axioms Funded.rank_le_one_of_semidefinite_short_null
#print axioms Funded.exists_symProduct_of_rank_le_one
#print axioms Funded.exists_short_factor_of_semidefinite_null
#print axioms Funded.exists_short_factor_of_null
#print axioms Funded.supportedFirstKernel_mono
#print axioms Funded.proportional_of_supported_kernel_union
#print axioms Funded.exists_shared_factor_of_two_nulls
#print axioms Funded.exists_shared_factor_for_null_family

open Lean Lean.Elab.Command in
run_cmd do
  for userName in [`CriticalEmbedding.Incidence.Funded.isSymm_of_semidefinite] do
    let helper := mkPrivateNameCore `CriticalEmbedding.Incidence.ShortNullReduction userName
    elabCommand (← `(#print axioms $(mkIdent helper)))

-- CodeDistance
#print axioms codeHasDistance_of_minors
#print axioms vandermondeCode_minors
#print axioms exists_constant_distance_code
#print axioms exists_thirteen_nonzero_code

-- JointJetFamily
#print axioms finiteJetValueCLM_apply
#print axioms finiteJetField_joint_contMDiff
#print axioms finiteJetValue_hasFDerivAt
#print axioms finiteFirstJetCLM_apply
#print axioms finiteFirstJet_hasFDerivAt
#print axioms finiteFirstJet_vertical_surjective
#print axioms finiteJetField_joint_material_derivative
#print axioms finiteJetField_joint_firstJets

open Lean Lean.Elab.Command in
run_cmd do
  for userName in [`CriticalEmbedding.Incidence.finiteJetField_zero, `CriticalEmbedding.Incidence.finiteJetField_add, `CriticalEmbedding.Incidence.finiteJetField_smul, `CriticalEmbedding.Incidence.joint_of_linear_values, `CriticalEmbedding.Incidence.mvfderiv_const_smul_scalar] do
    let helper := mkPrivateNameCore `CriticalEmbedding.Incidence.JointJetFamily userName
    elabCommand (← `(#print axioms $(mkIdent helper)))

-- GoodCopyDerivative
#print axioms copy_strength_mvfderiv_zero_on_tsupport
#print axioms copy_strength_differential_term_eq_zero

-- NestedSelectors
#print axioms exists_nested_site_selectors
#print axioms selector_mul_site_eq
#print axioms site_smul_selector_mvfderiv_eq_zero

-- OldGraphSparsity
#print axioms symProduct_entry_zero_iff_ratio
#print axioms supportedOn_symProduct_iff
#print axioms eq_of_agree_on_closed_star
#print axioms finrank_sparsePartners_le_degree_add_one

open Lean Lean.Elab.Command in
run_cmd do
  for userName in [`CriticalEmbedding.Incidence.symProduct_apply] do
    let helper := mkPrivateNameCore `CriticalEmbedding.Incidence.OldGraphSparsity userName
    elabCommand (← `(#print axioms $(mkIdent helper)))

-- OldRowSynthesis
#print axioms OldRows.recover_synth
#print axioms OldRows.reading_synth
#print axioms OldRows.synth_recover_iff
#print axioms OldRows.synth_injective_and_range
#print axioms OldRows.synth_with_line_squares
#print axioms OldRows.bilinearValue_synth
#print axioms OldRows.matrix_synth
#print axioms OldRows.formalMatrix_injective
#print axioms OldRows.congr_formalMatrix_synth
#print axioms OldRows.linearCombination_formalRow
#print axioms OldRows.linearCombination_formalRow_injective
#print axioms OldRows.span_formalRow

open Lean Lean.Elab.Command in
run_cmd do
  for userName in [`CriticalEmbedding.Incidence.OldRows.lineSum_neg, `CriticalEmbedding.Incidence.OldRows.sum_lineSum_mul, `CriticalEmbedding.Incidence.OldRows.sum_pointSum_mul, `CriticalEmbedding.Incidence.OldRows.congr_square] do
    let helper := mkPrivateNameCore `CriticalEmbedding.Incidence.OldRowSynthesis userName
    elabCommand (← `(#print axioms $(mkIdent helper)))

-- MeasuringCoupling
#print axioms MeasuringLayout.operator_apply
#print axioms MeasuringLayout.matrix_mulVec
#print axioms MeasuringLayout.matrix_entry
#print axioms MeasuringLayout.operator_on_plateau
#print axioms MeasuringLayout.solved_unassigned_row
#print axioms MeasuringLayout.solved_row_germ
#print axioms MeasuringLayout.measured_first_on_site
#print axioms MeasuringLayout.exists_solved_material
#print axioms MeasuringLayout.exists_measured_five_firsts
#print axioms MeasuringLayout.contDiffOn_operator
#print axioms MeasuringLayout.exists_solved_chart

-- ActualMasterRows
#print axioms combination_masterRows_eq
#print axioms actualMasterOutput_eq_weighted_aggregate
#print axioms masterRows_independent_of_zero_outputs

open Lean Lean.Elab.Command in
run_cmd do
  for userName in [`CriticalEmbedding.Incidence.sum_linear_by_receiver] do
    let helper := mkPrivateNameCore `CriticalEmbedding.Incidence.ActualMasterRows userName
    elabCommand (← `(#print axioms $(mkIdent helper)))

-- SiteCost
#print axioms active_sites_have_common_core
#print axioms site_cost_le_of_core_cost
#print axioms site_cost_le_of_loss_core_cost

-- The pulse is prescribed even when there are no donors.
example (pulse : Fin 1) :
    ∃ f : Fin 0 → Fin 1, Function.Injective f ∧ ∀ i, f i ≠ pulse :=
  exists_donor_allocation_avoiding_pulse (by decide) pulse

-- A pair may specialize to the very same material covector.
example {ι : Type*} (u e : ι → ℝ) :
    Funded.symProduct u u =
      -Funded.covectorSquare u + Funded.symProduct (fun i => u i + u i) u := by
  simpa using Funded.pair_payment_of_ne_zero u u e 1 1 0 1 (by simp)

-- A nonempty material space may still have no designated donor copies.
example : ∃ χ : SmoothPartitionOfUnity (Fin 0) 𝓘(ℝ, ℝ) ℝ (∅ : Set ℝ),
    χ.IsSubordinate (fun _ => (∅ : Set ℝ)) := by
  obtain ⟨χ, hχ, _⟩ := exists_common_smooth_copy_partition
    (I := 𝓘(ℝ, ℝ)) (F := ℝ) (s := (∅ : Set ℝ))
    isClosed_empty (fun _ : Fin 0 => (∅ : Set ℝ)) (fun _ => isOpen_empty) (empty_subset _)
  exact ⟨χ, hχ⟩

-- On the empty material space even the empty subfamily has empty intersection.
example : ∃ V : Fin 0 → Set Empty,
    ∀ f : Finset (Fin 0), (⋂ i ∈ f, closure (V i)) = ∅ := by
  let : ChartedSpace ℝ Empty := ChartedSpace.empty ℝ Empty
  let K : Fin 0 → Set Empty := fun _ => ∅
  obtain ⟨V, _, hiff⟩ := exists_material_buffers_preserving_all_incidence
    (H := ℝ) K K (fun _ => isCompact_empty) (fun _ => isOpen_empty) (fun _ => subset_rfl)
  exact ⟨V, fun f => (hiff f).2 (eq_empty_iff_forall_notMem.mpr (fun x => nomatch x))⟩

-- With no sites, every entry and every computed correction vanish.
example {κ ν X : Type*} (A : MeasuringLayout (Fin 0) κ ν)
    (η : Fin 0 → X → ℝ) (x : X) (p : ν → ℝ) : A.operator η x p = 0 := by
  funext i
  simp [MeasuringLayout.operator_apply]

-- A self-targeted slot of weight one solves p = b + p/2, so its solved
-- receiving potential is twice its baseline.
example (p b : Fin 1 → ℝ) :
    let A : MeasuringLayout Unit Unit (Fin 1) :=
      ⟨fun _ => (), fun _ => 0, fun _ => some ((), (1 : Fin 5))⟩
    Coefficients.Continuation.couplingOperator (A.operator (fun _ _ : Unit => (1 : ℝ)))
      ((1/2 : ℝ), ()) p = b → p 0 = 2 * b 0 := by
  dsimp only
  intro h
  have hrow := congrFun h (0 : Fin 1)
  change p 0 - (1/2 : ℝ) * _ = b 0 at hrow
  simp [MeasuringLayout.operator_apply, MeasuringLayout.slotWeight] at hrow
  linarith

end CriticalEmbedding.Incidence
