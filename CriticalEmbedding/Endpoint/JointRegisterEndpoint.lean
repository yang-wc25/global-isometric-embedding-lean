import CriticalEmbedding.Endpoint.RealSliceDimension
import CriticalEmbedding.Coefficients.RegisteredMaterialSites
import CriticalEmbedding.Coefficients.CommonMaterialProjection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Specialization of joint numerical and material exclusions

First fix the absolute dimension, a material atlas, its affine scalar family
and a countable list of real plane tests.  High-rank Gram incidence uses the
three registers and the atlas parameters jointly. A null projection in their
product gives conull sections in the scalar variables at almost every
register tuple.  Every numerical window contains such a tuple at which all
small pivot sublists also have full row rank.  The material window is chosen
after the numerical tuple. All ordinary, support and score readings use the
same scalar parameter and the same original measured matrices.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set MeasureTheory Manifold Matrix Module Coefficients Coefficients.Continuation Incidence
open Incidence.LargeSupport Incidence.OldClassification Incidence.BaselineBlocks Bundle
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances

section Registers

/-- All coordinate minors of size at most the specified integer. The
injected cells allow the same numerical coordinate to occur in different tests. -/
abbrev NumericalPivotTests (C : Type*) (K : ℕ) :=
  (k : Fin (K+1)) × (Fin k.val × Fin k.val ↪ C)

def numericalPivotWindow (C : Type*) (K : ℕ) : Set (C → ℝ) :=
  {w | ∀ test : NumericalPivotTests C K, (registerMinor test.2 w).det ≠ 0}

theorem numericalPivotWindow_open_dense (C : Type*) [Fintype C] (K : ℕ) :
    IsOpen (numericalPivotWindow C K) ∧ Dense (numericalPivotWindow C K) := by
  classical
  exact registerMinorsOpenDense (fun t : NumericalPivotTests C K => t.1.val) (fun t => t.2)

/-- An arbitrary small row injection has full rank on its entire original
column register: select one column minor of the corresponding size. -/
theorem rowRank_of_numericalPivotWindow {C I O U : Type*} [Fintype C] [Fintype I] [Fintype U]
    {K : ℕ} {w : C → ℝ} (hw : w ∈ numericalPivotWindow C K)
    (cell : O × U ↪ C) (row : I ↪ O) (hsize : Fintype.card I ≤ K) (hcap : K ≤ Fintype.card U) :
    (Matrix.of fun i u => w (cell (row i,u))).rank = Fintype.card I := by
  classical
  let e := (Fintype.equivFin I).symm
  let j : Fin (Fintype.card I) ↪ U := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using hsize.trans hcap))
  let ij := ((e.toEmbedding.trans row).prodMap j).trans cell
  let test : NumericalPivotTests C K := ⟨⟨Fintype.card I, by omega⟩, ij⟩
  let P := Matrix.of (fun i u => w (cell (row i,u)))
  have hdet : ((P.submatrix e (Equiv.refl U)).submatrix id j).det ≠ 0 := hw test
  have h := fullSelectedRowRank (P.submatrix e (Equiv.refl U)) j hdet
  exact (P.rank_submatrix e (Equiv.refl U)).symm.trans (by simpa using h)

/-- Fubini only uses the null product projection. No regularity of its
sections, no common open set of good sections, and no choice of a later
material window enter the dimension comparison. -/
theorem numericalPivotWindow_jointSection {C : Type*} [Fintype C] {p K : ℕ}
    (V : Set (C → ℝ)) (hV : IsOpen V) (hne : V.Nonempty)
    (bad : Set ((C → ℝ) × (Fin p → ℝ)))
    (hbad : (volume : Measure ((C → ℝ) × (Fin p → ℝ))) ((V ×ˢ univ) ∩ bad) = 0) :
    ∃ w ∈ V, w ∈ numericalPivotWindow C K ∧ ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), (w,t) ∉ bad := by
  have ⟨ho,hd⟩ := numericalPivotWindow_open_dense C K
  have feasible : (V ∩ numericalPivotWindow C K).Nonempty := hd.inter_open_nonempty V hV hne
  have positive := (hV.inter ho).measure_pos volume feasible
  have hprod := measure_eq_zero_iff_ae_notMem.mp hbad
  rw [Measure.volume_eq_prod] at hprod
  have fibers := Measure.ae_ae_of_ae_prod hprod
  obtain ⟨w,⟨hw,hm⟩,hsec⟩ :=
    ((frequently_ae_mem_iff.mpr positive.ne').and_eventually fibers).exists
  refine ⟨w,hw,hm,?_⟩
  filter_upwards [hsec] with t ht
  exact fun h => ht ⟨⟨hw,mem_univ t⟩,h⟩

/-- Coordinates of a joint jet incidence in a single ordinary Euclidean
parameter block. The indices of the numerical and affine variables are
preserved by the given enumeration. -/
def jointRegisterCoordinates {C : Type*} {p q : ℕ} (e : Fin q ≃ C ⊕ Fin p) :
    (Fin q → ℝ) ≃ᵐ ((C → ℝ) × (Fin p → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : C ⊕ Fin p => ℝ) e).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : C ⊕ Fin p => ℝ))

theorem jointRegisterCoordinates_volume {C : Type*} [Fintype C] {p q : ℕ} (e : Fin q ≃ C ⊕ Fin p) :
    MeasurePreserving (jointRegisterCoordinates e) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : C ⊕ Fin p => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : C ⊕ Fin p => ℝ) e)

/-- Volume agrees even for a projected set not yet known to be measurable. -/
theorem jointRegisterCoordinates_preimage {C : Type*} [Fintype C] {p q : ℕ} (e : Fin q ≃ C ⊕ Fin p)
    (S : Set ((C → ℝ) × (Fin p → ℝ))) : volume ((jointRegisterCoordinates e) ⁻¹' S) = volume S :=
  (jointRegisterCoordinates_volume e).measure_preimage_equiv S

/-- Number of elementary names which any rank-10000 principal pivot
can read in the actual funded star. -/
def materialPivotCapacity (n : ℕ) : ℕ := 10000*(846*ceilSqrt n-1+1)

theorem materialPivotCapacity_fits {n : ℕ} (hn : realSliceDimensionThreshold ≤ n) :
    materialPivotCapacity n ≤ min ((n/20)/5) (n/20-2*((n/20)/5)) := by
  have hreg : max (absoluteBoundedSparseGramFee 846).choose
      (absoluteSmallPivotRegisterCapacity 846).choose ≤ n :=
    (le_max_right _ _).trans (realSlice_provider hn)
  exact (absoluteSmallPivotRegisterCapacity 846).choose_spec n ((le_max_right _ _).trans hreg)
    _ (materialProvider_degree n)

private theorem selectedRegister_card {I N : Type*} [Fintype I] (names : Finset N) (incl : I ↪ N) :
    Fintype.card {i : I // incl i ∈ names} ≤ names.card := by
  let f : {i : I // incl i ∈ names} → ↥names := fun i => ⟨incl i.val,i.property⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (incl.injective (congrArg Subtype.val e))
  simpa using Fintype.card_le_of_injective f hi

variable {O Lf Rt Jh A₁ B₁ U : Type*}
  [Fintype O] [Fintype Lf] [Fintype Rt] [Fintype Jh] [Fintype A₁] [Fintype B₁] [Fintype U]
local notation "Cells" => RegisterCells O U A₁ Lf B₁ Rt

/-- The old unused coordinates and the two private registers are read
from the same tuple; the selected names may depend on a pivot. -/
theorem threeRanks_of_numericalPivotWindow {K : ℕ} {w : Cells → ℝ}
    (hw : w ∈ numericalPivotWindow Cells K) (h₀ : K ≤ Fintype.card U)
    (h₁ : K ≤ Fintype.card Lf) (h₂ : K ≤ Fintype.card Rt) :
    RegisteredShort.SmallRegisterRanks (J := Jh) K w := by
  intro S hS
  let old : O ↪ RegisteredNames O A₁ B₁ Jh := Function.Embedding.inl
  let lef : A₁ ↪ RegisteredNames O A₁ B₁ Jh := Function.Embedding.inl.trans Function.Embedding.inr
  let rig : B₁ ↪ RegisteredNames O A₁ B₁ Jh := (Function.Embedding.inl.trans Function.Embedding.inr).trans Function.Embedding.inr
  let cO : O × U ↪ Cells := Function.Embedding.inl
  let cL : A₁ × Lf ↪ Cells := Function.Embedding.inl.trans Function.Embedding.inr
  let cR : B₁ × Rt ↪ Cells := Function.Embedding.inr.trans Function.Embedding.inr
  exact ⟨rowRank_of_numericalPivotWindow hw cO (Function.Embedding.subtype _) (by simpa only [← Nat.card_eq_fintype_card, old, Function.Embedding.inl_apply] using (selectedRegister_card S old).trans hS) h₀,
    rowRank_of_numericalPivotWindow hw cL (Function.Embedding.subtype _) (by simpa only [← Nat.card_eq_fintype_card, lef, Function.Embedding.trans_apply, Function.Embedding.inl_apply, Function.Embedding.inr_apply] using (selectedRegister_card S lef).trans hS) h₁,
    rowRank_of_numericalPivotWindow hw cR (Function.Embedding.subtype _) (by simpa only [← Nat.card_eq_fintype_card, rig, Function.Embedding.trans_apply, Function.Embedding.inl_apply, Function.Embedding.inr_apply] using (selectedRegister_card S rig).trans hS) h₂⟩

theorem smallRegisterRanks_of_materialPivots {n : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (h₀ : n/20-2*((n/20)/5) ≤ Fintype.card U)
    (h₁ : (n/20)/5 ≤ Fintype.card Lf) (h₂ : (n/20)/5 ≤ Fintype.card Rt)
    {w : Cells → ℝ} (hw : w ∈ numericalPivotWindow Cells (materialPivotCapacity n)) :
    RegisteredShort.SmallRegisterRanks (J := Jh) (materialPivotCapacity n) w := by
  have cap := materialPivotCapacity_fits hn
  exact threeRanks_of_numericalPivotWindow hw ((cap.trans (min_le_right _ _)).trans h₀)
    ((cap.trans (min_le_left _ _)).trans h₁) ((cap.trans (min_le_left _ _)).trans h₂)

end Registers

section Planes

variable {E H M N O Lf Rt Jh A₁ B₁ U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [Fintype O] [Fintype Lf] [Fintype Rt] [Fintype Jh] [Fintype A₁] [Fintype B₁] [Fintype U]
  {n p v : ℕ}

local notation "Cells" => RegisterCells O U A₁ Lf B₁ Rt
local notation "Plane" => MaterialRegisteredPlane E M N O Lf Rt Jh A₁ B₁ U n v

/-- The full real fixed-plane conclusion on the actual registered samples.
The material point ranges over the target of the nominated chart only. -/
def MaterialRegisteredPlane.avoidsFull (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (w : Cells → ℝ) (t : Fin p → ℝ) : Prop :=
  ∀ y ∈ (extChartAt I T.center).target, ∀ D : Matrix (Fin v) (Fin v) ℝ,
    D.IsSymm → D ≠ 0 → (∀ i j, j ∉ T.star i → D i j = 0) → 3 ≤ D.rank →
      let P := T.samples A coords f₀ w t y
      P*D*P.transpose ≠ 0

/-- The unresolved high-rank projection for this registered plane, this
atlas and this base field. The pair contains the original register cells
and all scalar perturbations in their stipulated common coordinates. -/
def MaterialRegisteredPlane.jointHighRankBad (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) :
    Set ((Cells → ℝ) × (Fin p → ℝ)) :=
  {z | ∃ y ∈ (extChartAt I T.center).target, ∃ D : Matrix (Fin v) (Fin v) ℝ,
    D.IsSymm ∧ D ≠ 0 ∧ (∀ i j, j ∉ T.star i → D i j = 0) ∧ 10000 < D.rank ∧
      let P := T.samples A coords f₀ z.1 z.2 y
      P*D*P.transpose = 0}

theorem MaterialRegisteredPlane.avoidsFull_iff (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (w : Cells → ℝ) (t : Fin p → ℝ) :
    T.avoidsFull A coords f₀ w t ↔ T.avoids A coords f₀ w t ∧ (w,t) ∉ T.jointHighRankBad A coords f₀ := by
  constructor
  · intro hf
    refine ⟨fun y hy D hs hz hstar lo _ => hf y hy D hs hz hstar lo,?_⟩
    rintro ⟨y,hy,D,hs,hz,hstar,rank,zero⟩
    exact hf y hy D hs hz hstar (by omega) zero
  · rintro ⟨hl,hh⟩ y hy D hs hz hstar lo _P zero
    by_cases hr : D.rank ≤ 10000
    · exact hl y hy D hs hz hstar lo hr zero
    · exact hh ⟨y,hy,D,hs,hz,hstar,by omega,zero⟩

/-- First derivatives of the actual registered global potentials, in the
full material chart basis. This table retains all tangent coordinates even
when the Gram test is performed on a prescribed codimension-two subspace. -/
def MaterialRegisteredPlane.intrinsicSamples (T : Plane) (w : Cells → ℝ)
    (g : N → M → ℝ) (x : M) (hx : x ∈ (extChartAt I T.center).source) :
    Matrix (Fin n) (Fin v) ℝ :=
  Matrix.of fun i j => mvfderiv I (registeredScalarFields T.oldLeft T.oldRight w T.names g (T.label j)) x
    (materialChartBasis T.basis hx i)

theorem MaterialRegisteredPlane.fullTable_eq_intrinsic (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (w : Cells → ℝ) (t : Fin p → ℝ)
    (x : M) (hx : x ∈ (extChartAt I T.center).source) :
    Matrix.of (affineRegisteredPlaneTable A coords f₀ T.basis T.names (Equiv.refl (Fin n)).toEmbedding T.center
      T.label T.oldLeft T.oldRight w (t,extChartAt I T.center x)) =
        T.intrinsicSamples w (affineGlobalField A f₀ (coords t)) x hx := by
  ext i j
  exact affineRegisteredPlaneTable_intrinsic A coords f₀ hf T.basis T.oldLeft T.oldRight w T.names T.label
    t T.center x hx i j

theorem MaterialRegisteredPlane.samples_eq_intrinsic (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (w : Cells → ℝ) (t : Fin p → ℝ)
    (x : M) (hx : x ∈ (extChartAt I T.center).source) :
    T.samples A coords f₀ w t (extChartAt I T.center x) =
      (T.intrinsicSamples w (affineGlobalField A f₀ (coords t)) x hx).submatrix T.plane id := by
  unfold MaterialRegisteredPlane.samples
  rw [RegisteredShort.prescribed_plane_eq, T.fullTable_eq_intrinsic A coords f₀ hf w t x hx]

/-- A sparse stress vanishing on the full table of material first
derivatives also vanishes on the chosen true plane. All formal ranks above
two are therefore ruled out by full plane avoidance, with no support-count
upper bound on the relation coefficients. -/
theorem MaterialRegisteredPlane.rank_le_two_of_intrinsic_gram_zero (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (w : Cells → ℝ) (t : Fin p → ℝ)
    (full : T.avoidsFull A coords f₀ w t) (x : M) (hx : x ∈ (extChartAt I T.center).source)
    (D : Matrix (Fin v) (Fin v) ℝ) (hs : D.IsSymm) (hstar : ∀ i j, j ∉ T.star i → D i j = 0)
    (hz : let P := T.intrinsicSamples w (affineGlobalField A f₀ (coords t)) x hx
      P*D*P.transpose = 0) : D.rank ≤ 2 := by
  by_contra! high
  have hnz : D ≠ 0 := by rintro rfl; simp at high
  apply full _ ((extChartAt I T.center).map_source hx) D hs hnz hstar (by omega)
  rw [T.samples_eq_intrinsic A coords f₀ hf w t x hx]
  let P := T.intrinsicSamples w (affineGlobalField A f₀ (coords t)) x hx
  change (P*D*P.transpose).submatrix T.plane T.plane = 0
  rw [show P*D*P.transpose = 0 from hz]
  rfl

/-- The supported kernel is computed using the registered material
gradients on the full tangent space. Both stresses may have arbitrary
rank before imposing the two simultaneous Gram equations. -/
def MaterialRegisteredPlane.intrinsicNullPair (T : Plane) (w : Cells → ℝ) (g : N → M → ℝ) : Prop :=
  ∀ x : M, ∀ hx : x ∈ (extChartAt I T.center).source,
    let P := T.intrinsicSamples w g x hx
    ∀ D F : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → F.IsSymm →
      (∀ i j, j ∉ T.star i → D i j = 0) → (∀ i j, j ∉ T.star i → F i j = 0) →
      P*D*P.transpose = 0 → P*F*P.transpose = 0 → D.rank ≤ 2 ∧ F.rank ≤ 2 ∧
        Module.finrank ℝ (Funded.supportedFirstKernel P
          (columnSet D ∪ columnSet F)) ≤ 1

/-- The pair-kernel election is conull on the original scalar parameter
at the fixed pivot tuple. Full-plane avoidance removes both bounded-rank
premises from this intrinsic statement. -/
theorem MaterialRegisteredPlane.ae_intrinsicNullPair (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (hn : realSliceDimensionThreshold ≤ n)
    (w : Cells → ℝ) (small : RegisteredShort.SmallRegisterRanks (J := Jh) (materialPivotCapacity n) w) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), T.avoidsFull A coords f₀ w t →
      T.intrinsicNullPair (I := I) w (affineGlobalField A f₀ (coords t)) := by
  have cap := (materialPivotCapacity_fits hn).trans (min_le_left _ _)
  have hpair := RegisteredShort.ae_registered_pair_kernel w small T.oldLeft T.oldRight T.label
    (by omega) A coords f₀ hf T.basis T.names T.center
  filter_upwards [hpair] with t ht
  intro all x hx P D F hD hF hsD hsF hPD hPF
  have hd := T.rank_le_two_of_intrinsic_gram_zero A coords f₀ hf w t all x hx D hD hsD hPD
  have he := T.rank_le_two_of_intrinsic_gram_zero A coords f₀ hf w t all x hx F hF hsF hPF
  have h := ht _ ((extChartAt I T.center).map_source hx) (846*ceilSqrt n-1)
    (by unfold materialPivotCapacity; omega) T.star T.degree D F hD hF hd he hsD hsF
  rw [T.fullTable_eq_intrinsic A coords f₀ hf w t x hx] at h
  exact ⟨hd,he,h⟩

/-- Three actual blocks of free global scalar names. The old block uses
unused basic entries, and the two receivers use their private registers. -/
def MaterialRegisteredPlane.threeRawLists (T : Plane) {ℓ : ℕ}
    (oldAxis : Fin ℓ ↪ U) (leftAxis : Fin ℓ ↪ Lf) (rightAxis : Fin ℓ ↪ Rt) : Fin 3 → Fin ℓ ↪ N :=
  let old : U ↪ RegisteredInputs Lf Rt U Jh :=
    (Function.Embedding.inl.trans Function.Embedding.inr).trans Function.Embedding.inr
  let lef : Lf ↪ RegisteredInputs Lf Rt U Jh := Function.Embedding.inl
  let rig : Rt ↪ RegisteredInputs Lf Rt U Jh := Function.Embedding.inl.trans Function.Embedding.inr
  ![(oldAxis.trans old).trans T.names, (leftAxis.trans lef).trans T.names, (rightAxis.trans rig).trans T.names]

/-- On each complex test plane a single integer projection retains half
of each of the three raw register lists. This quantifies over every actual
axis sublist of the stipulated size and all planes, including moving planes. -/
def MaterialRegisteredPlane.commonRawProjection (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (t : Fin p → ℝ) : Prop :=
  let ℓ := (n/20)/5
  ∀ (o : Fin ℓ ↪ U) (l : Fin ℓ ↪ Lf) (r : Fin ℓ ↪ Rt) (a : ℕ), n-2 ≤ a →
    ∀ x ∈ (extChartAt I T.center).target, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
      ∃ Q : Matrix (Fin (ℓ/2)) (Fin a) (Fin (3*(ℓ/2)+1)), ∀ j : Fin 3,
        let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ T.basis (T.threeRawLists o l r j) T.center (t,x))
        let L := Matrix.of fun i k => ((Q i k).val : ℂ)
        (L*(H₀*P.map (algebraMap ℝ ℂ))).rank = ℓ/2

theorem MaterialRegisteredPlane.ae_commonRawProjection (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (hn : realSliceDimensionThreshold ≤ n) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), T.commonRawProjection A coords f₀ t := by
  classical
  have tail := (fixedDimensionThreshold_covers (realSlice_fixed hn)).1
  unfold MaterialRegisteredPlane.commonRawProjection
  refine ae_all_iff.mpr fun o => ae_all_iff.mpr fun l => ae_all_iff.mpr fun r => ae_all_iff.mpr fun a => ?_
  by_cases ha : n-2 ≤ a
  · have h := ae_affineRegisters_commonProjection A coords f₀ hf T.basis (T.threeRawLists o l r) T.center
      rfl (by omega) ha
    exact h.mono fun _ ht _ => ht
  · exact Filter.Eventually.of_forall fun _ ha' => (ha ha').elim

/-- The fixed-family incidence in the coordinates used by Euclidean local
projection. Both halves of the parameter are obtained from the original
joint vector; the chart point and the same sparse stress remain separate. -/
def MaterialRegisteredPlane.flatHighLocus (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) {q : ℕ}
    (e : Fin q ≃ Cells ⊕ Fin p) (W : Set (Cells → ℝ)) : Set ((Fin q → ℝ) × E) :=
  {z | let a := jointRegisterCoordinates e z.1
    a.1 ∈ W ∧ z.2 ∈ (extChartAt I T.center).target ∧ ∃ D : Matrix (Fin v) (Fin v) ℝ,
      D.IsSymm ∧ D ≠ 0 ∧ (∀ i j, j ∉ T.star i → D i j = 0) ∧ 10000 < D.rank ∧
        let P := T.samples A coords f₀ a.1 a.2 z.2
        P*D*P.transpose = 0}

/-- D may establish the joint projection on a single finite-coordinate
space. Its outer measure is exactly the measure of the bad pair set consumed
by the subsequent two parameter elections. -/
theorem MaterialRegisteredPlane.flatHighProjection_volume (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) {q : ℕ}
    (e : Fin q ≃ Cells ⊕ Fin p) (W : Set (Cells → ℝ)) :
    volume (Prod.fst '' T.flatHighLocus A coords f₀ e W) =
      volume ((W ×ˢ (univ : Set (Fin p → ℝ))) ∩ T.jointHighRankBad A coords f₀) := by
  let S := (W ×ˢ (univ : Set (Fin p → ℝ))) ∩ T.jointHighRankBad A coords f₀
  have he : Prod.fst '' T.flatHighLocus A coords f₀ e W = (jointRegisterCoordinates e) ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨⟨a,y⟩,⟨hw,hy,D,hs,hnz,hstar,hr,hzero⟩,rfl⟩
      exact ⟨⟨hw,mem_univ _⟩,y,hy,D,hs,hnz,hstar,hr,hzero⟩
    · rintro ⟨hw,y,hy,D,hs,hnz,hstar,hr,hzero⟩
      exact ⟨(z,y),⟨hw.1,hy,D,hs,hnz,hstar,hr,hzero⟩,rfl⟩
  exact (congrArg volume he).trans (jointRegisterCoordinates_preimage e S)

/-- Bounded Gram projections at a specified register tuple in the full-minor
window. Only the material coordinates are differentiated on this branch. -/
theorem MaterialRegisteredPlane.ae_avoids_of_numericalPivots (T : Plane)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ j)) (hn : realSliceDimensionThreshold ≤ n)
    (h₀ : n/20-2*((n/20)/5) ≤ Fintype.card U)
    (h₁ : (n/20)/5 ≤ Fintype.card Lf) (h₂ : (n/20)/5 ≤ Fintype.card Rt)
    (w : Cells → ℝ) (hw : w ∈ numericalPivotWindow Cells (materialPivotCapacity n)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), T.avoids A coords f₀ w t := by
  classical
  have htail : max (absoluteBoundedSparseGramFee 846).choose
      (absoluteSmallPivotRegisterCapacity 846).choose ≤ n :=
    (le_max_right _ _).trans (realSlice_provider hn)
  have small := smallRegisterRanks_of_materialPivots (Jh := Jh) hn h₀ h₁ h₂ hw
  have hnull := RegisteredShort.bounded_sparse_fixed_numerics
    (C := 846) (Δ := 846*ceilSqrt n-1) w small T.oldLeft T.oldRight T.label
    ((le_max_left _ _).trans htail) (le_refl (n-2)) (materialProvider_degree n)
    (le_refl (materialPivotCapacity n)) T.star T.degree A coords f₀ hf T.basis T.names T.plane T.center
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
  intro y hy D hs hz supp lo hi _P hzero
  exact ht ⟨(t,y),⟨⟨mem_univ _,hy⟩,D,hs,hz,supp,lo,hi,hzero⟩,rfl⟩

/-- A countable family of actual high-rank projections can be localized
to the numerical window on which the register pivots are already valid. -/
theorem jointHighRankBad_library_null {Γ : Type*} [Countable Γ] (T : Γ → Plane)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (W : Set (Cells → ℝ))
    (hh : ∀ γ, volume ((W ×ˢ (univ : Set (Fin p → ℝ))) ∩ (T γ).jointHighRankBad A coords f₀) = 0) :
    volume ((W ×ˢ (univ : Set (Fin p → ℝ))) ∩ ⋃ γ, (T γ).jointHighRankBad A coords f₀) = 0 := by
  apply measure_mono_null (t := ⋃ γ, (W ×ˢ (univ : Set (Fin p → ℝ))) ∩ (T γ).jointHighRankBad A coords f₀)
    _ (measure_iUnion_null hh)
  rintro z ⟨hw,hz⟩
  obtain ⟨γ,hγ⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨γ,hw,hγ⟩

/-- Choose a single numerical tuple for this atlas and this library of
tests. The exceptional high-rank set is measured only in the joint
parameter space restricted to the open feasible register window. -/
theorem elect_jointRegisteredPlanes {Γ : Type*} [Countable Γ]
    (hn : realSliceDimensionThreshold ≤ n) (h₀ : n/20-2*((n/20)/5) ≤ Fintype.card U)
    (h₁ : (n/20)/5 ≤ Fintype.card Lf) (h₂ : (n/20)/5 ≤ Fintype.card Rt)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (T : Γ → Plane) (W : Set (Cells → ℝ)) (hW : IsOpen W) (hne : W.Nonempty)
    (hh : ∀ γ, volume (((W ∩ numericalPivotWindow Cells (materialPivotCapacity n)) ×ˢ (univ : Set (Fin p → ℝ)))
      ∩ (T γ).jointHighRankBad A coords f₀) = 0) :
    ∃ w ∈ W, w ∈ numericalPivotWindow Cells (materialPivotCapacity n) ∧
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ γ, (T γ).avoidsFull A coords f₀ w t := by
  let V := W ∩ numericalPivotWindow Cells (materialPivotCapacity n)
  have geom := numericalPivotWindow_open_dense Cells (materialPivotCapacity n)
  obtain ⟨w,hw,hpivot,hhigh⟩ := numericalPivotWindow_jointSection (K := materialPivotCapacity n)
    V (hW.inter geom.1) (geom.2.inter_open_nonempty W hW hne)
    (⋃ γ, (T γ).jointHighRankBad A coords f₀) (jointHighRankBad_library_null T A coords f₀ V hh)
  have hlow := ae_all_iff.mpr (fun γ => (T γ).ae_avoids_of_numericalPivots A coords f₀ hf hn h₀ h₁ h₂ w hpivot)
  refine ⟨w,hw.1,hpivot,?_⟩
  filter_upwards [hlow,hhigh] with t small large
  intro γ
  exact ((T γ).avoidsFull_iff A coords f₀ w t).mpr
    ⟨small γ, fun hz => large (mem_iUnion.mpr ⟨γ,hz⟩)⟩

/-- A marked real-family projection for the joint high-rank test. Each
normal is holomorphic in the complexified numerical and raw readings. The
countable cover must contain every true high-rank zero of this fixed atlas.
The material point and the normalized stress parameters can be carried by
the chart-dependent real host. Surjectivity in the actual flat parameter
coordinates is required at the marked zeros only. -/
theorem MaterialRegisteredPlane.jointHighRankBad_null_of_markedNormals
    (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    {q : ℕ} (e : Fin q ≃ Cells ⊕ Fin p) (W : Set (Cells → ℝ))
    {K : Type*} [Countable K] {X : K → Type*}
    [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
    (d height width : K → ℕ) (domain marked : ∀ k, Set ((Fin q → ℝ) × X k))
    (raw : ∀ k, (Fin q → ℝ) × X k → Fin (d k) → ℝ)
    (normal : ∀ k, X k → (Fin (d k) → ℂ) → Fin (height k) → Fin (width k) → ℂ)
    (opened : ∀ k, IsOpen (domain k)) (smoothRaw : ∀ k, ContDiffOn ℝ ∞ (raw k) (domain k))
    (smooth : ∀ k, ContDiffOn ℝ ∞
      (fun z : (Fin q → ℝ) × X k => normal k z.2 (realCoefficientSlice (d k) (raw k z))) (domain k))
    (zero : ∀ k z, z ∈ marked k → z ∈ domain k ∧ normal k z.2 (realCoefficientSlice (d k) (raw k z)) = 0)
    (sub : ∀ k z, z ∈ marked k → Function.Surjective (fderiv ℝ (fun t => raw k (t,z.2)) z.1))
    (hol : ∀ k z, z ∈ marked k → DifferentiableAt ℂ (normal k z.2) (realCoefficientSlice (d k) (raw k z)))
    (onto : ∀ k z, z ∈ marked k →
      Function.Surjective (fderiv ℂ (normal k z.2) (realCoefficientSlice (d k) (raw k z))))
    (fee : ∀ k, Module.finrank ℝ (X k) < height k * width k)
    (cover : ∀ a y, (a,y) ∈ T.flatHighLocus A coords f₀ e W → ∃ k, ∃ x : X k, (a,x) ∈ marked k) :
    volume ((W ×ˢ (univ : Set (Fin p → ℝ))) ∩ T.jointHighRankBad A coords f₀) = 0 := by
  have small (k : K) : volume (Prod.fst '' marked k) = 0 := by
    apply complexMarked_realParameter_projection_null (domain k) (opened k) (raw k) (smoothRaw k)
      (normal k) (smooth k) (marked k) (zero k) (sub k) (hol k)
    intro z hz
    rw [LinearMap.range_eq_top.mpr (onto k z hz),finrank_top]
    have dim : Module.finrank ℂ (Fin (height k) → Fin (width k) → ℂ) = height k * width k := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_fin_fun]
    rw [dim]
    exact fee k
  rw [← T.flatHighProjection_volume A coords f₀ e W]
  apply measure_mono_null (t := ⋃ k, Prod.fst '' marked k) _ (measure_iUnion_null small)
  rintro _ ⟨⟨b,y⟩,h,rfl⟩
  obtain ⟨k,x,hx⟩ := cover b y h
  exact mem_iUnion.mpr ⟨k,(b,x),hx,rfl⟩

end Planes

section TrueRows

variable {a d m n v : ℕ}

/-- Row data needed when the registered plane excludes every sparse
rank from three onwards. The norm, number or support of the nonzero
row coefficients need not be estimated independently. -/
structure RegisteredScoreRows (R : Matrix (Fin m) (Fin d) ℝ)
    (P : Matrix (Fin a) (Fin v) ℝ) (star : Fin v → Finset (Fin v)) where
  row : Fin m → Matrix (Fin v) (Fin v) ℝ
  symmetric : ∀ k, (row k).IsSymm
  support : ∀ k i j, j ∉ star i → row k i j = 0
  faithful : Function.Injective (fundedFormalCombination row)
  restrict : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin a) (Fin a) ℝ
  reading : ∀ k, restrict (R k) = P * row k * P.transpose

def MeasuredScoreRows.toRegistered {R : Matrix (Fin m) (Fin d) ℝ}
    {P : Matrix (Fin a) (Fin v) ℝ} {star : Fin v → Finset (Fin v)}
    (T : MeasuredScoreRows R P star n) : RegisteredScoreRows R P star :=
  ⟨T.row,T.symmetric,T.support,T.faithful,T.restrict,T.reading⟩

theorem RegisteredScoreRows.formal {R : Matrix (Fin m) (Fin d) ℝ}
    {P : Matrix (Fin a) (Fin v) ℝ} {star : Fin v → Finset (Fin v)}
    (T : RegisteredScoreRows R P star) (c : Fin m → ℝ) :
    (fundedFormalCombination T.row c).IsSymm ∧ ∀ i j, j ∉ star i → fundedFormalCombination T.row c i j = 0 := by
  constructor
  · ext i j
    change (∑ k, c k • T.row k) j i = (∑ k, c k • T.row k) i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun x : ℝ => c k*x) ((T.symmetric k).apply i j)
  · intro i j h
    change (∑ k, c k • T.row k) i j = 0
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_eq_zero fun k _ => by rw [T.support k i j h,mul_zero]

theorem RegisteredScoreRows.sparse_of_full {R : Matrix (Fin m) (Fin d) ℝ}
    {P : Matrix (Fin a) (Fin v) ℝ} {star : Fin v → Finset (Fin v)}
    (T : RegisteredScoreRows R P star) {Δ : ℕ} (hdeg : ∀ j, (star j).card ≤ Δ+1)
    (full : ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → D ≠ 0 →
      (∀ i j, j ∉ star i → D i j = 0) → 3 ≤ D.rank → P*D*P.transpose ≠ 0) :
    SparseSpecialSynthesis R v Δ := by
  refine ⟨fundedFormalCombination T.row,star,T.faithful,hdeg,?_⟩
  intro c hc
  let D := fundedFormalCombination T.row c
  obtain ⟨hs,hstar⟩ := T.formal c
  refine ⟨hs,?_,hstar⟩
  by_contra! high
  change 2 < D.rank at high
  have hz : D ≠ 0 := by
    intro he
    simp [he] at high
  exact full D hs hz hstar (by omega) (sampled_gram_zero_of_score_relation R T.row P T.restrict T.reading c hc)

end TrueRows

section ScoreCharts

variable {E H M N O Lf Rt Jh A₁ B₁ U Γ K L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [Fintype O] [Fintype Lf] [Fintype Rt] [Fintype Jh] [Fintype A₁] [Fintype B₁] [Fintype U]
  [Fintype K] [Fintype L] {n p v : ℕ}

local notation "Cells" => RegisterCells O U A₁ Lf B₁ Rt
local notation "Plane" => MaterialRegisteredPlane E M N O Lf Rt Jh A₁ B₁ U n v

/-- The actual old and optional row identities for each erased/retained
score subtable. Its relation space is computed after these material rows
and the register tuple have been substituted. -/
def MaterialScoreChart.registeredRows (Q : MaterialScoreChart n E K L)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (w : Cells → ℝ) (T : Γ → Plane) (t : Fin p → ℝ) (c : M)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) : Prop :=
  ∀ y ∈ (extChartAt I c).target,
    let u := materialScoreInput protectedNames names (fun z => materialScoreJets A coords f₀ c (t,z)) y
    u ∈ Q.domain → ∀ e : Finset (Fin (verticalSlotCount n)), e.card ≤ 35*ceilSqrt n →
      ∀ s : Finset L, s.card = (123*n+39)/40 →
        let R := Matrix.of (retainedSpecialScoreTable protectedNames e s (Q.old u) (Q.optional u))
        ∃ γ, (T γ).center = c ∧ Nonempty (RegisteredScoreRows R ((T γ).samples A coords f₀ w t y) (T γ).star)

theorem MaterialScoreChart.sparse_of_avoidsFull (Q : MaterialScoreChart n E K L)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (w : Cells → ℝ) (T : Γ → Plane) (t : Fin p → ℝ) (c : M)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (all : ∀ γ, (T γ).avoidsFull A coords f₀ w t)
    (rows : Q.registeredRows A coords f₀ w T t c protectedNames names) :
    Q.sparse protectedNames names (extChartAt I c).target (fun y => materialScoreJets A coords f₀ c (t,y)) v := by
  intro y hy _u hu e he s hs
  obtain ⟨γ,hc,⟨r⟩⟩ := rows y hy hu e he s hs
  exact r.sparse_of_full (T γ).degree (all γ y (by rw [hc]; exact hy))

/-- Checked full-rank row identities imply raw score exclusion at the
elected parameter with no extra short-relation rank bound. -/
theorem excludes_of_joint_registered_rows
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (w : Cells → ℝ) (T : Γ → Plane) (t : Fin p → ℝ)
    (Q : A.centers → MaterialScoreChart n E K L)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (all : ∀ γ, (T γ).avoidsFull A coords f₀ w t)
    (raw : AllMaterialScoreCharts A (affineGlobalField A f₀ (coords t)) Q protectedNames names v)
    (c : A.centers) (rows : (Q c).registeredRows A coords f₀ w T t c protectedNames names) :
    (Q c).excludes protectedNames names (extChartAt I (c : M)).target
      (fun y => materialScoreJets A coords f₀ c (t,y)) :=
  raw c ((Q c).sparse_of_avoidsFull A coords f₀ w T t c protectedNames names all rows)

end ScoreCharts

section Material

variable {E H M N O Lf Rt Jh A₁ B₁ U Γ Λ Ω D Site K L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [Fintype O] [Fintype Lf] [Fintype Rt] [Fintype Jh] [Fintype A₁] [Fintype B₁] [Fintype U]
  [Countable Γ] [Countable Λ] [Countable Ω] [Countable D] [Fintype K] [Fintype L]
  {n p v f k m d : ℕ}

local notation "Cells" => RegisterCells O U A₁ Lf B₁ Rt
local notation "Plane" => MaterialRegisteredPlane E M N O Lf Rt Jh A₁ B₁ U n v
local notation "Support" => MaterialSupportChart n (f+1) k m E N (Mark n d f m)

/-- At a good numerical tuple the conull scalar election combines the
complete registered-plane test with the original support and ordinary
readings, the signed inertia and the retained raw score tests. -/
theorem ae_jointRegisterMaterial (hn : realSliceDimensionThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (w : Cells → ℝ) (T : Γ → Plane)
    (small : RegisteredShort.SmallRegisterRanks (J := Jh) (materialPivotCapacity n) w)
    (planes : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ γ, (T γ).avoidsFull A coords f₀ w t)
    (b : Module.Basis (Fin n) ℝ E)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (count : D → ℕ) (live : ∀ j, Fin (count j) ↪ N) (active : D → Finset Site)
    (name : Site → Finset (Fin (2*(n/2)))) (siteColor : Site → Fin (fundedColors n))
    (hc : ∀ j, Set.InjOn siteColor (↑(active j) : Set Site))
    (hinv : ∀ j, verticalSlotCount n ≤ count j+inertiaBatchSlots n+13603*(n*ceilSqrt n))
    (hsize : ∀ j a, a ∈ (active j).image name → a.card ≤ 2)
    (B : Λ → OrdinaryFirstInventory E M N n) (center : Ω → M) (S : Ω → Support)
    (hq : f+1 = (n-1).choose 2) (hm : d+1+2*m < n)
    (hfoot : ∀ j, MapsTo (S j).foot (S j).host (extChartAt I (center j)).target)
    (Q : A.centers → MaterialScoreChart n E K L) (protect : Finset (Fin (verticalSlotCount n)))
    (names : K ⊕ OrdinaryScoreName protect ↪ N) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      (∀ γ, (T γ).avoidsFull A coords f₀ w t) ∧
      MaterialRankInertia I (affineGlobalField A f₀ (coords t)) joint basic color count live active name ∧
      MaterialIncidenceReadings A coords f₀ w T B center S t ∧
      (∀ γ, (T γ).intrinsicNullPair (I := I) w (affineGlobalField A f₀ (coords t))) ∧
      (∀ γ, (T γ).commonRawProjection A coords f₀ t) ∧
      AllMaterialScoreCharts A (affineGlobalField A f₀ (coords t)) Q protect names v ∧
      ∀ c : A.centers, (Q c).registeredRows A coords f₀ w T t c protect names →
        (Q c).excludes protect names (extChartAt I (c : M)).target (fun y => materialScoreJets A coords f₀ c (t,y)) := by
  have hdim : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have low := planes.mono (fun t ht γ => (((T γ).avoidsFull_iff A coords f₀ w t).mp (ht γ)).1)
  have inc := ae_material_incidence_readings A coords f₀ hf w T B center S low
    (realSlice_numerics hn).positive hq hm hfoot
  have ranks := ae_realSliceRankInertia hn A coords f₀ hf b hdim joint basic color count live active name siteColor hc hinv hsize
  have scores := ae_allMaterialScoreCharts (realSlice_fixed hn) A coords f₀ hf hdim Q protect names v
  have pairs := ae_all_iff.mpr fun γ => (T γ).ae_intrinsicNullPair A coords f₀ hf hn w small
  have projections := ae_all_iff.mpr fun γ => (T γ).ae_commonRawProjection A coords f₀ hf hn
  filter_upwards [planes,ranks,inc,scores,pairs,projections] with t hfull hr hs hraw hpair hproj
  exact ⟨hfull,hr,hs,fun γ => hpair γ (hfull γ),hproj,hraw,
    excludes_of_joint_registered_rows A coords f₀ w T t Q protect names hfull hraw⟩

/-- Elect the numerical tuple after fixing the material atlas and the
library involved in the joint projection. Once chosen, it works in every
subsequent nonempty open scalar window with arbitrary additional conull
conditions. A single scalar witness is returned for all the measured tests. -/
theorem elect_jointRegisterMaterial (hn : realSliceDimensionThreshold ≤ n)
    (h₀ : n/20-2*((n/20)/5) ≤ Fintype.card U) (h₁ : (n/20)/5 ≤ Fintype.card Lf)
    (h₂ : (n/20)/5 ≤ Fintype.card Rt)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (T : Γ → Plane) (W : Set (Cells → ℝ)) (hW : IsOpen W) (hne : W.Nonempty)
    (hh : ∀ γ, volume (((W ∩ numericalPivotWindow Cells (materialPivotCapacity n)) ×ˢ (univ : Set (Fin p → ℝ)))
      ∩ (T γ).jointHighRankBad A coords f₀) = 0) :
    ∃ w ∈ W, w ∈ numericalPivotWindow Cells (materialPivotCapacity n) ∧
      ∀ (b : Module.Basis (Fin n) ℝ E) (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N)
        (color : Fin (2*(n/2)) → Bool) (count : D → ℕ) (live : ∀ j, Fin (count j) ↪ N)
        (active : D → Finset Site) (name : Site → Finset (Fin (2*(n/2)))) (siteColor : Site → Fin (fundedColors n)),
      (∀ j, Set.InjOn siteColor (↑(active j) : Set Site)) →
      (∀ j, verticalSlotCount n ≤ count j+inertiaBatchSlots n+13603*(n*ceilSqrt n)) →
      (∀ j a, a ∈ (active j).image name → a.card ≤ 2) →
      ∀ (B : Λ → OrdinaryFirstInventory E M N n) (center : Ω → M) (S : Ω → Support),
      f+1 = (n-1).choose 2 → d+1+2*m < n → (∀ j, MapsTo (S j).foot (S j).host (extChartAt I (center j)).target) →
      ∀ (Q : A.centers → MaterialScoreChart n E K L) (protect : Finset (Fin (verticalSlotCount n)))
        (names : K ⊕ OrdinaryScoreName protect ↪ N) (extra : (Cells → ℝ) → FiniteJetParameters A N → Prop),
      (∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), extra w (coords t)) →
      ∀ V : Set (FiniteJetParameters A N), IsOpen V → V.Nonempty →
        ∃ t : Fin p → ℝ, coords t ∈ V ∧ extra w (coords t) ∧
          (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (affineGlobalField A f₀ (coords t) i)) ∧
          (∀ γ, (T γ).avoidsFull A coords f₀ w t) ∧
          MaterialRankInertia I (affineGlobalField A f₀ (coords t)) joint basic color count live active name ∧
          MaterialIncidenceReadings A coords f₀ w T B center S t ∧
          (∀ γ, (T γ).intrinsicNullPair (I := I) w (affineGlobalField A f₀ (coords t))) ∧
          (∀ γ, (T γ).commonRawProjection A coords f₀ t) ∧
          AllMaterialScoreCharts A (affineGlobalField A f₀ (coords t)) Q protect names v ∧
          ∀ c : A.centers, (Q c).registeredRows A coords f₀ w T t c protect names →
            (Q c).excludes protect names (extChartAt I (c : M)).target
              (fun y => materialScoreJets A coords f₀ c (t,y)) := by
  obtain ⟨w,hw,hp,hfull⟩ := elect_jointRegisteredPlanes hn h₀ h₁ h₂ A coords f₀ hf T W hW hne hh
  refine ⟨w,hw,hp,?_⟩
  intro b joint basic color count live active name siteColor hc hinv hsize B center S hq hm foot
    Q protect names extra hx V ho hV
  have small := smallRegisterRanks_of_materialPivots (Jh := Jh) hn h₀ h₁ h₂ hp
  have hall := ae_jointRegisterMaterial hn A coords f₀ hf w T small hfull b joint basic color count live
    active name siteColor hc hinv hsize B center S hq hm foot Q protect names
  have opened : IsOpen (coords ⁻¹' V) := ho.preimage coords.continuous
  obtain ⟨u,hu⟩ := hV
  have nonempty : (coords ⁻¹' V).Nonempty := ⟨coords.symm u, by simpa using hu⟩
  obtain ⟨t,ht,hx,all⟩ := ((frequently_ae_mem_iff.mpr (opened.measure_pos volume nonempty).ne').and_eventually
    (hx.and hall)).exists
  exact ⟨t,ht,hx,fun i => (hf i).add (finiteJetField_contMDiff A _ i),all⟩

/-- The material coordinate transport of a global stress can choose an
admissible chart depending on that stress. The marked row identities in
this consumer carry no bound at 10000. -/
theorem rawDeletion_of_jointRegisterMaterial {V : Type*} [Zero V]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (w : Cells → ℝ) (T : Γ → Plane) (t : Fin p → ℝ)
    (Q : A.centers → MaterialScoreChart n E K L) (protect : Finset (Fin (verticalSlotCount n)))
    (names : K ⊕ OrdinaryScoreName protect ↪ N)
    (all : ∀ γ, (T γ).avoidsFull A coords f₀ w t)
    (raw : AllMaterialScoreCharts A (affineGlobalField A f₀ (coords t)) Q protect names v)
    (held : M → Fin (verticalSlotCount n) → V → ℝ) (optional : M → L → V → ℝ)
    (read : ∀ (x : M) (z : V), ∃ c : A.centers,
      let e := extChartAt I (c : M)
      let jets := fun y => materialScoreJets A coords f₀ c (t,y)
      let u := materialScoreInput protect names jets (e x)
      x ∈ e.source ∧ u ∈ (Q c).domain ∧ (Q c).registeredRows A coords f₀ w T t c protect names ∧
        ∃ z' : Fin (criticalDim n) → ℝ, (z' = 0 → z = 0) ∧
          (∀ i, held x i z = 0 → actualRawHeldScore protect names (Q c).pack (jets (e x)) ((Q c).old u) i z' = 0) ∧
          (∀ i, optional x i z = 0 → dotProduct ((Q c).optional u i) z' = 0)) :
    RawDeletionExclusion held optional (35*ceilSqrt n) ((123*n+39)/40) := by
  intro x e he s hs z hheld hopt
  obtain ⟨c,hx,hdom,hrows,z',hz,ha,hb⟩ := read x z
  apply hz
  exact excludes_of_joint_registered_rows A coords f₀ w T t Q protect names all raw c hrows
    _ ((extChartAt I (c : M)).map_source hx) hdom e he s hs z'
    (fun i hi => ha i (hheld i hi)) (fun i hi => hb i (hopt i hi))

end Material

end CriticalEmbedding.Endpoint
