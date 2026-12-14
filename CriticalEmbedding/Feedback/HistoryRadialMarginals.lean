import CriticalEmbedding.Feedback.HistoryRadialStrata
import CriticalEmbedding.Feedback.PhysicalAngleMarginal

/-! # Projecting the exact angular and radial product

The coordinates of two letters are independent even if the two
arity lists coincide. Apply the two marginal identities to the full
product before restricting to the open cells. Use measurable hulls
to cover events defined by readings on partial windows.
-/

noncomputable section
open Set Function MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped Classical BigOperators Topology ENNReal NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Endpoint.PhysicalAngles Installation Convergence CriticalEmbedding.SignedPencils.P04
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

local notation "law" k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))
local notation "body" k => nativeRadialBody (nativeSamplingUnitBall k)
local notation "sheet" k => compactMaterialHaar (body k) (law k)

def historyOtherMass {s : ℕ} (a : Fin s → ℕ) (i : Fin s) : ℝ≥0∞ :=
  ∏ j ∈ Finset.univ.erase i, (law (a j)) (body (a j))

theorem history_mass_limit (count arityCap : ℕ) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ {s : ℕ} (a : Fin s → ℕ), s ≤ count → (∀ i, a i ≤ arityCap) →
      ∀ j, (historyOtherMass a j).toReal ≤ fee := by
  let Layout := Σ s : Fin (count+1), Fin s.val → Fin (arityCap+1)
  let mass := fun l : Layout => fun i : Fin l.1.val => (historyOtherMass (fun j => (l.2 j).val) i).toReal
  let price := fun l => ∑ i, mass l i
  have nn (l : Layout) (i : Fin l.1.val) : 0 ≤ mass l i := ENNReal.toReal_nonneg
  have pn (l : Layout) : 0 ≤ price l := Finset.sum_nonneg (fun i _ => nn l i)
  refine ⟨max 1 (∑ l, price l),le_max_left _ _,?_⟩
  intro s a bounded short i
  let l : Layout := ⟨⟨s,Nat.lt_succ_of_le bounded⟩,fun j => ⟨a j,Nat.lt_succ_of_le (short j)⟩⟩
  have first : mass l i ≤ price l :=
    Finset.single_le_sum (fun j _ => nn l j) (Finset.mem_univ i)
  have second : price l ≤ ∑ w, price w :=
    Finset.single_le_sum (fun w _ => pn w) (Finset.mem_univ l)
  exact first.trans (second.trans (le_max_right _ _))

#print axioms historyOtherMass
#print axioms history_mass_limit

theorem history_radial_marginal {s : ℕ} (a : Fin s → ℕ) (i : Fin s) :
    (radialMomentHaar a).map (sheetRead (fun j => body (a j)) i) =
      historyOtherMass a i • (sheet (a i)) := by
  letI (k : ℕ) := nativeMark_volume_haar k
  letI (j : Fin s) := nativeRadialLaw_haar (k:=a j) (volume : Measure (NativeMarkSource 96 (a j)))
  exact sheet_marginal (fun j => law (a j)) (fun j => body (a j))
    (fun j => (history_radial_sheet (a j)).1) i

#print axioms history_radial_marginal

theorem history_radial_pair {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (i : Fin s) (j : Fin t)
    (E₀ : Set ((body (a i)) × (body (b j)))) :
    let read := sheetRead (fun l => body (a l)) i
    let proj := sheetRead (fun l => body (b l)) j
    ((radialMomentHaar a).prod (radialMomentHaar b)).real (Prod.map read proj ⁻¹' E₀) ≤
      ((historyOtherMass a i).toReal*(historyOtherMass b j).toReal)*
        ((sheet (a i)).prod (sheet (b j))).real E₀ := by
  intro read proj
  let μ := sheet (a i)
  let ν := sheet (b j)
  letI (k : ℕ) := nativeMark_volume_haar k
  letI (k : ℕ) := nativeRadialLaw_haar (k:=k) (volume : Measure (NativeMarkSource 96 k))
  letI : IsFiniteMeasure μ := (compactMaterialHaar_spec _ _ (history_radial_sheet (a i)).1).1
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec _ _ (history_radial_sheet (b j)).1).1
  have finite {r : ℕ} (c : Fin r → ℕ) : IsFiniteMeasure (radialMomentHaar c) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun l => (history_radial_sheet (c l)).1))).1
  letI := finite a
  letI := finite b
  have mr : Measurable read := sheet_read_measurable _ _
  have mp : Measurable proj := sheet_read_measurable _ _
  apply (measureReal_mono (Set.preimage_mono (f:=Prod.map read proj)
    (subset_toMeasurable (μ.prod ν) E₀))).trans_eq
  rw [measureReal_def,←Measure.map_apply (mr.prodMap mp) (measurableSet_toMeasurable _ _),
    ←Measure.map_prod_map _ _ mr mp]
  unfold read proj
  rw [history_radial_marginal,history_radial_marginal,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.smul_apply,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,measure_toMeasurable]
  <;> rfl

#print axioms history_radial_pair

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
