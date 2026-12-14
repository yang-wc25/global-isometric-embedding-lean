import CriticalEmbedding.Coefficients.NativeActiveMaterialPartition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth squares with the original supports in the selected material charts. -/

noncomputable section
open Set Function Filter Manifold CriticalEmbedding.Installation
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

section SquaredMaterialPartition

variable {κ : Type*} [Fintype κ]
  (P : SmoothPartitionOfUnity κ 𝓘(ℝ,CriticalEmbedding.E n) M (univ:Set M))

/-- The denominator is evaluated on the already selected physical
partition. It is positive at every material point, even when no global
inhabitedness assumption is made on the manifold or the index type. -/
def materialPartitionEnergy (x:M) : ℝ := ∑ i : κ,(P i x)^2

theorem materialPartitionEnergy_pos (x:M) : 0<materialPartitionEnergy P x := by
  obtain ⟨i,positive⟩ := P.exists_pos_of_mem (mem_univ x)
  have term : (P i x)^2≤materialPartitionEnergy P x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (P j x)) (Finset.mem_univ i)
  exact (sq_pos_of_pos positive).trans_le term

theorem materialPartitionEnergy_contMDiff :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (materialPartitionEnergy P) := by
  change ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x:M => ∑ i : κ,(P i x)^2)
  exact ContMDiff.sum (t:=Finset.univ) (fun i _ => (P i).contMDiff.pow 2)

/-- A smooth amplitude is obtained by normalising the entire finite
vector of weights, before any Gaussian family is selected. No square
root of an individual partition function is taken. -/
def materialSquareAmplitude (i:κ) (x:M) : ℝ :=
  P i x * (Real.sqrt (materialPartitionEnergy P x))⁻¹

theorem materialSquareAmplitude_contMDiff (i:κ) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (materialSquareAmplitude P i) := by
  have reciprocal : ContMDiff IM 𝓘(ℝ,ℝ) ∞
      (fun x:M => (Real.sqrt (materialPartitionEnergy P x))⁻¹) := by
    intro x
    have positive := materialPartitionEnergy_pos P x
    exact ((Real.contDiffAt_sqrt positive.ne').inv (Real.sqrt_pos.2 positive).ne').comp_contMDiffAt
      (materialPartitionEnergy_contMDiff P x)
  exact (P i).contMDiff.mul reciprocal

theorem materialSquareAmplitude_nonneg (i:κ) (x:M) :
    0≤materialSquareAmplitude P i x :=
  mul_nonneg (P.nonneg i x) (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem materialSquareAmplitude_sum_sq (x:M) :
    ∑ i : κ,(materialSquareAmplitude P i x)^2=1 := by
  unfold materialSquareAmplitude
  simp_rw [mul_pow]
  rw [←Finset.sum_mul,inv_pow,Real.sq_sqrt (materialPartitionEnergy_pos P x).le]
  change materialPartitionEnergy P x * (materialPartitionEnergy P x)⁻¹=1
  exact mul_inv_cancel₀ (materialPartitionEnergy_pos P x).ne'

theorem materialSquareAmplitude_le_one (i:κ) (x:M) :
    materialSquareAmplitude P i x≤1 := by
  have leSum : (materialSquareAmplitude P i x)^2≤∑ j : κ,(materialSquareAmplitude P j x)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (materialSquareAmplitude P j x)) (Finset.mem_univ i)
  rw [materialSquareAmplitude_sum_sq] at leSum
  nlinarith [materialSquareAmplitude_nonneg P i x]

theorem materialSquareAmplitude_support (i:κ) :
    Function.support (materialSquareAmplitude P i)=Function.support (P i : M→ℝ) := by
  ext x
  have nonzero : (Real.sqrt (materialPartitionEnergy P x))⁻¹≠0 :=
    inv_ne_zero (Real.sqrt_pos.2 (materialPartitionEnergy_pos P x)).ne'
  change P i x * (Real.sqrt (materialPartitionEnergy P x))⁻¹≠0 ↔ P i x≠0
  rw [mul_ne_zero_iff]
  exact ⟨And.left,fun hx => ⟨hx,nonzero⟩⟩

theorem materialSquareAmplitude_tsupport (i:κ) :
    tsupport (materialSquareAmplitude P i)=tsupport (P i : M→ℝ) := by
  change closure (Function.support (materialSquareAmplitude P i))=closure (Function.support (P i : M→ℝ))
  rw [materialSquareAmplitude_support]

/-- The weights consumed by the mean table are exactly the squares of
these smooth amplitudes, with the same material supports and index set. -/
def materialSquarePartition : SmoothPartitionOfUnity κ 𝓘(ℝ,CriticalEmbedding.E n) M (univ:Set M) where
  toFun i := ⟨fun x => (materialSquareAmplitude P i x)^2,
    (materialSquareAmplitude_contMDiff P i).pow 2⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := sq_nonneg _
  sum_eq_one' x _ := by
    change (∑ᶠ i,(materialSquareAmplitude P i x)^2)=1
    simpa only [finsum_eq_sum_of_fintype] using materialSquareAmplitude_sum_sq P x
  sum_le_one' x := by
    change (∑ᶠ i,(materialSquareAmplitude P i x)^2)≤1
    simpa only [finsum_eq_sum_of_fintype] using (materialSquareAmplitude_sum_sq P x).le

theorem materialSquarePartition_apply (i:κ) (x:M) :
    materialSquarePartition P i x=(materialSquareAmplitude P i x)^2 := rfl

theorem materialSquarePartition_tsupport (i:κ) :
    tsupport (materialSquarePartition P i : M→ℝ)=tsupport (P i : M→ℝ) := by
  have same : Function.support (materialSquarePartition P i : M→ℝ)=
      Function.support (materialSquareAmplitude P i) := by
    ext x
    change (materialSquareAmplitude P i x)^2≠0 ↔ materialSquareAmplitude P i x≠0
    constructor
    · intro nonzero zero
      exact nonzero (by rw [zero]; norm_num)
    · exact fun nonzero => pow_ne_zero _ nonzero
  change closure (Function.support (materialSquarePartition P i : M→ℝ))=_
  rw [same]
  exact materialSquareAmplitude_tsupport P i

theorem materialSquarePartition_subordinate {U : κ→Set M} (subordinate : P.IsSubordinate U) :
    (materialSquarePartition P).IsSubordinate U := by
  intro i
  rw [materialSquarePartition_tsupport]
  exact subordinate i

theorem materialSquarePartition_chart_square (e : OpenPartialHomeomorph M Model) (i:κ) :
    materialChartPart e (materialSquarePartition P i)=
      (fun z => (materialChartPart e (materialSquareAmplitude P i) z)^2) := by
  funext z
  by_cases hz : z∈e.target
  · simp only [materialChartPart,indicator_of_mem hz,Function.comp_apply,materialSquarePartition_apply]
  · simp only [materialChartPart,indicator_of_notMem hz,zero_pow (by decide : (2:ℕ)≠0)]

/-- The same chart extension works for both the energy weights and the
actual smooth amplitudes. Squaring the latter recovers the former on
the whole Euclidean model, including outside the chart. -/
theorem materialSquarePartition_chart
    (e : κ→OpenPartialHomeomorph M Model) (maximal : ∀ i,e i∈IsManifold.maximalAtlas IM ∞ M)
    (source : ∀ i,tsupport (P i : M→ℝ)⊆(e i).source) :
    let amplitude := fun i => materialChartPart (e i) (materialSquareAmplitude P i)
    (∀ i,ContDiff ℝ ∞ (amplitude i) ∧ HasCompactSupport (amplitude i) ∧
      tsupport (amplitude i)=e i '' tsupport (P i : M→ℝ) ∧
      materialChartPart (e i) (materialSquarePartition P i)=(fun z => (amplitude i z)^2)) ∧
    (∀ x:M,∑ i : κ,(e i).source.indicator (fun x => (amplitude i ((e i) x))^2) x=1) ∧
    ∀ J:ℕ,∃ C>0,∀ i,∀ k≤J,∀ z:Model,‖iteratedFDeriv ℝ k (amplitude i) z‖≤C := by
  classical
  intro amplitude
  have supports (i:κ) : tsupport (materialSquareAmplitude P i)⊆(e i).source := by
    rw [materialSquareAmplitude_tsupport]
    exact source i
  have regular (i:κ) := materialChartPart_regular (e i) (maximal i)
    (materialSquareAmplitude P i) (materialSquareAmplitude_contMDiff P i) (supports i)
  refine ⟨?_,?_,?_⟩
  · intro i
    exact ⟨(regular i).1,(regular i).2,
      (materialChartPart_tsupport (e i) (materialSquareAmplitude P i) (supports i)).trans
        (congrArg (fun K:Set M => e i '' K) (materialSquareAmplitude_tsupport P i)),
      materialSquarePartition_chart_square P (e i) i⟩
  · intro x
    have each (i:κ) :
        (e i).source.indicator (fun x => (amplitude i ((e i) x))^2) x=(materialSquareAmplitude P i x)^2 := by
      by_cases hx : x∈(e i).source
      · rw [indicator_of_mem hx]
        exact congrArg (fun t:ℝ => t^2) (materialChartPart_on_source (e i) (materialSquareAmplitude P i) hx)
      · rw [indicator_of_notMem hx]
        have zero : materialSquareAmplitude P i x=0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (supports i h))
        rw [zero]
        norm_num
    simpa only [each] using materialSquareAmplitude_sum_sq P x
  · intro J
    have bounded (i:κ) (k:Fin (J+1)) :
        ∃ B:ℝ,0≤B ∧ ∀ z,‖iteratedFDeriv ℝ k.val (amplitude i) z‖≤B := by
      let f := iteratedFDeriv ℝ k.val (amplitude i)
      have continuous : Continuous f := (regular i).1.continuous_iteratedFDeriv (by simp)
      have compact : HasCompactSupport f := (regular i).2.iteratedFDeriv (𝕜:=ℝ) k.val
      obtain ⟨B,price⟩ := (compact.isCompact_range continuous).bddAbove_image continuous_norm.continuousOn
      exact ⟨max B 0,le_max_right _ _,fun z =>
        (price ⟨f z,⟨z,rfl⟩,rfl⟩).trans (le_max_left _ _)⟩
    choose B nonneg bound using bounded
    let total := ∑ i : κ,∑ k,B i k
    have nn (i:κ) : 0≤∑ k,B i k := Finset.sum_nonneg (fun k _ => nonneg i k)
    have totalNN : 0≤total := Finset.sum_nonneg (fun i _ => nn i)
    refine ⟨total+1,by linarith,?_⟩
    intro i k hk z
    let j:Fin (J+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    have inRow : B i j≤∑ l,B i l :=
      Finset.single_le_sum (fun l _ => nonneg i l) (Finset.mem_univ j)
    have inTotal : (∑ l,B i l)≤total :=
      Finset.single_le_sum (fun l _ => nn l) (Finset.mem_univ i)
    exact (bound i j z).trans (inRow.trans (inTotal.trans (by linarith)))

#print axioms materialSquarePartition
#print axioms materialSquarePartition_chart

end SquaredMaterialPartition
section PhysicalBumpNormalization

variable {κ : Type*} [Fintype κ]
  (bump : κ→M→ℝ) (smooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (bump i))
  (nonneg : ∀ i x,0≤bump i x) (covered : ∀ x,∃ i,bump i x=1)

include nonneg covered in
theorem material_bump_sum_pos (x:M) : 0<∑ i : κ,bump i x := by
  obtain ⟨i,one⟩ := covered x
  have lower := Finset.single_le_sum (fun j _=>nonneg j x) (Finset.mem_univ i)
  rw [one] at lower
  exact zero_lt_one.trans_le lower

/-- This is the physical partition passed to the original square
amplitude construction. It normalises the chosen bumps directly. -/
def normalizedMaterialPartition : SmoothPartitionOfUnity κ 𝓘(ℝ,CriticalEmbedding.E n) M (univ:Set M) where
  toFun i := ⟨fun x=>bump i x/(∑ j : κ,bump j x),by
    have total : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x:M=>∑ j : κ,bump j x) :=
      ContMDiff.sum (t:=Finset.univ) (fun j _=>smooth j)
    intro x
    exact (smooth i x).div₀ (total x) (material_bump_sum_pos bump nonneg covered x).ne'⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := div_nonneg (nonneg i x) (material_bump_sum_pos bump nonneg covered x).le
  sum_eq_one' x _ := by
    change (∑ᶠ i,bump i x/(∑ j : κ,bump j x))=1
    rw [finsum_eq_sum_of_fintype,←Finset.sum_div]
    exact div_self (material_bump_sum_pos bump nonneg covered x).ne'
  sum_le_one' x := by
    change (∑ᶠ i,bump i x/(∑ j : κ,bump j x))≤1
    rw [finsum_eq_sum_of_fintype,←Finset.sum_div,div_self
      (material_bump_sum_pos bump nonneg covered x).ne']

theorem normalizedMaterialPartition_tsupport (i:κ) :
    tsupport (normalizedMaterialPartition (n:=n) bump smooth nonneg covered i : M→ℝ)=tsupport (bump i) := by
  apply congrArg closure
  ext x
  change bump i x/(∑ j : κ,bump j x)≠0 ↔ bump i x≠0
  rw [div_ne_zero_iff]
  exact ⟨And.left,fun hx => ⟨hx,(material_bump_sum_pos bump nonneg covered x).ne'⟩⟩

/-- Squaring after this normalisation gives exactly the original bumps
divided by their Euclidean energy. The same partition and same labels
are retained for every subsequent Gaussian table. -/
theorem normalizedMaterialPartition_amplitude (i:κ) (x:M) :
    materialSquareAmplitude (normalizedMaterialPartition (n:=n) bump smooth nonneg covered) i x=
      bump i x*(Real.sqrt (∑ j : κ,(bump j x)^2))⁻¹ := by
  classical
  let total := ∑ j : κ,bump j x
  let energy := ∑ j : κ,(bump j x)^2
  have ht : 0<total := material_bump_sum_pos bump nonneg covered x
  have he : 0<energy := by
    obtain ⟨j,one⟩ := covered x
    have lower := Finset.single_le_sum (fun l _=>sq_nonneg (bump l x)) (Finset.mem_univ j)
    rw [one,one_pow] at lower
    exact zero_lt_one.trans_le lower
  have eqn : materialPartitionEnergy (normalizedMaterialPartition (n:=n) bump smooth nonneg covered) x=
      energy/total^2 := by
    change (∑ j : κ,(bump j x/total)^2)=energy/total^2
    simp_rw [div_pow]
    exact (Finset.sum_div ..).symm
  rw [materialSquareAmplitude,eqn,Real.sqrt_div he.le,Real.sqrt_sq ht.le]
  change (bump i x/total)*(Real.sqrt energy/total)⁻¹=bump i x*(Real.sqrt energy)⁻¹
  field_simp [ht.ne',(Real.sqrt_pos.2 he).ne']

end PhysicalBumpNormalization

#print axioms normalizedMaterialPartition_amplitude

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
