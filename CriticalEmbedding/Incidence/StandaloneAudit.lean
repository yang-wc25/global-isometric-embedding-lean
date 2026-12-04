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

end CriticalEmbedding.Incidence
