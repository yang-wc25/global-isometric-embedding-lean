import CriticalEmbedding.Coefficients.RewrittenAffineMetric
import CriticalEmbedding.Coefficients.RewrittenLiveRows
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Matrix.Basis

/-!
# Separation of the prescribed metric from an entire real material table

With a fixed character candidate, a combination of the held rows has
only q scalar coefficients. Pulling its formal tensor back to the raw
elementary firsts preserves this parameter count even when the pullback
matrix is dense. At equality with the prescribed metric the full material
Gram map has all its symmetric coordinates as normal directions.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Function Manifold MeasureTheory Incidence Incidence.LargeSupport Incidence.FundedBaseline Incidence.OldRows
  Incidence.OldClassification Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

private local instance prescribedMatrixNorm {A B : Type*} [Fintype A] [Fintype B] :
    NormedAddCommGroup (Matrix A B ℝ) := inferInstanceAs (NormedAddCommGroup (A → B → ℝ))

private local instance prescribedMatrixSpace {A B : Type*} [Fintype A] [Fintype B] :
    NormedSpace ℝ (Matrix A B ℝ) := inferInstanceAs (NormedSpace ℝ (A → B → ℝ))

section Separation

variable {n q : ℕ}

/-- The metric contraction counts both orders of each off-diagonal pair. -/
def realMetricPair (A Q : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j * Q i j

/-- Matrix units recover the coefficients of a functional without choosing
a fiber norm. -/
private theorem functional_on_matrix (L : Module.Dual ℝ (Matrix (Fin n) (Fin n) ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    L A = realMetricPair A (fun i j => L (Matrix.single i j 1)) := by
  calc
    L A = L (∑ i, ∑ j, Matrix.single i j (A i j)) := congrArg L (Matrix.matrix_eq_sum_single A)
    _ = ∑ i, ∑ j, A i j * L (Matrix.single i j 1) := by
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have h : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℝ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [h,map_smul,smul_eq_mul]

private theorem transpose_metricPair (A Q : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm) :
    realMetricPair A Q.transpose = realMetricPair A Q := by
  unfold realMetricPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z => z * Q i j) (hs.apply i j)

private theorem symmetrize_metricPair (A Q : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm) :
    realMetricPair A ((2:ℝ)⁻¹ • (Q+Q.transpose)) = realMetricPair A Q := by
  have h : realMetricPair A ((2:ℝ)⁻¹ • (Q+Q.transpose)) =
      (2:ℝ)⁻¹ * (realMetricPair A Q + realMetricPair A Q.transpose) := by
    unfold realMetricPair
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h,transpose_metricPair A Q hs]
  ring

/-- The actual row annihilator contains a real symmetric stress with
unit contraction against the prescribed metric. The choice is pointwise. -/
theorem exists_realMetricStress_of_outside_span (rows : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i, (rows i).IsSymm) (g : Matrix (Fin n) (Fin n) ℝ) (hg : g.IsSymm)
    (hout : g ∉ Submodule.span ℝ (range rows)) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm ∧ Q ≠ 0 ∧ realMetricPair g Q = 1 ∧
      ∀ i, realMetricPair (rows i) Q = 0 := by
  let W := Submodule.span ℝ (range rows)
  have hq : W.mkQ g ≠ 0 := by
    change Submodule.Quotient.mk g ≠ (0 : Matrix (Fin n) (Fin n) ℝ ⧸ W)
    exact fun h => hout ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨T,hT⟩ := Module.Projective.exists_dual_eq_one ℝ hq
  let L := T.comp W.mkQ
  let Z : Matrix (Fin n) (Fin n) ℝ := fun i j => L (Matrix.single i j 1)
  let Q := (2:ℝ)⁻¹ • (Z+Z.transpose)
  have hsym : Q.IsSymm := by
    ext i j
    change (2:ℝ)⁻¹ * (Z j i + Z i j) = (2:ℝ)⁻¹ * (Z i j + Z j i)
    rw [add_comm (Z j i)]
  have he (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) : realMetricPair A Q = L A :=
    (symmetrize_metricPair A Z hA).trans (functional_on_matrix L A).symm
  have hunit : realMetricPair g Q = 1 := (he g hg).trans hT
  refine ⟨Q,hsym,?_,hunit,?_⟩
  · intro hz
    simpa [hz,realMetricPair] using hunit
  · intro i
    have hmem : rows i ∈ W := Submodule.subset_span ⟨i,rfl⟩
    have hz : W.mkQ (rows i) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    rw [he _ (hs i)]
    change T (W.mkQ (rows i)) = 0
    rw [hz,map_zero]

/-- If a fixed right side cannot be attained by any coefficients, its
negative is outside the whole linear span as well. -/
theorem metricOutsideSpan_of_full_combinations (rows : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) (h : ∀ u, combination rows u ≠ -g) :
    g ∉ Submodule.span ℝ (range rows) := by
  intro hmem
  have hn := (Submodule.span ℝ (range rows)).neg_mem hmem
  rw [← Fintype.range_linearCombination] at hn
  obtain ⟨u,hu⟩ := hn
  exact h u (by simpa only [combination,Fintype.linearCombination_apply] using hu)

end Separation

section FullTable

variable {q n d p : ℕ} {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype J]

private theorem congruence_symmetric {A B : Type*} [Fintype A]
    (C : Matrix B A ℝ) (F : Matrix A A ℝ) (hF : F.IsSymm) : (C*F*C.transpose).IsSymm := by
  change F.transpose = F at hF
  change (C*F*C.transpose).transpose = _
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hF,Matrix.mul_assoc]

private theorem combination_symmetric_rows {A : Type*} (F : Fin q → Matrix A A ℝ)
    (h : ∀ i, (F i).IsSymm) (u : Fin q → ℝ) : (combination F u).IsSymm := by
  ext i j
  change combination F u j i = combination F u i j
  simp only [combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun a => u k * a) ((h k).apply i j)

/-- Pull all q formal rows through the fixed numerical coefficients
before the affine incidence test. Its witnesses are just q scalars. -/
theorem fullMeasuredMetric_projection_null (C : Matrix (Fin d) J ℝ) (B : Fin q → Matrix J J ℝ)
    (hsB : ∀ i, (B i).IsSymm) (V : Set X) (hV : IsOpen V)
    (g : X → Matrix (Fin n) (Fin n) ℝ) (hgs : ∀ x, (g x).IsSymm) (hg : ContDiffOn ℝ ∞ g V)
    (hpos : ∀ x ∈ V, (g x).PosDef)
    (raw : (Fin p → ℝ) × X → Matrix (Fin n) (Fin d) ℝ) (hs : ContDiffOn ℝ ∞ raw (univ ×ˢ V))
    (hsub : ∀ t x, x ∈ V → Surjective (fderiv ℝ (fun u => raw (u,x)) t))
    (hfee : Module.finrank ℝ X + q < (n+1).choose 2) :
    volume (Prod.fst '' {z ∈ univ ×ˢ V | ∃ u : Fin q → ℝ,
      combination (actualRows (raw z*C) B) u = -(g z.2)}) = 0 := by
  let F := actualRows C B
  let W := combinationLinearMap F
  have hsym (i : Fin q) : (F i).IsSymm := congruence_symmetric C _ (hsB i)
  have hd : Module.finrank ℝ X + Module.finrank ℝ (Fin q → ℝ) < (n+1).choose 2 := by
    rwa [Module.finrank_fin_fun]
  let W' : (Fin q → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ := W.toContinuousLinearMap
  have smoothW : ContDiff ℝ ∞ (fun u : Fin q → ℝ => W u) := W'.contDiff
  have hn := markedAffineMetric_projection_null (fun u : Fin q → ℝ => W u)
    (combination_symmetric_rows F hsym) smoothW V hV g hgs hg raw hs hd
  apply measure_mono_null _ hn
  rintro _ ⟨z,⟨hz,u,hu⟩,rfl⟩
  refine ⟨z,⟨hz,hpos _ hz.2,hsub _ _ hz.2,u,?_⟩,rfl⟩
  change raw z*combination (actualRows C B) u*(raw z).transpose = _
  rw [FlagStarRows.combination_actualRows] at hu ⊢
  simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using hu

/-- The whole held count leaves strictly more equations than coefficients
plus a material point in every dimension at least two. -/
theorem heldFullMetricBill (hn : 2 ≤ n) (hq : q = (n-1).choose 2) : n + q < (n+1).choose 2 := by
  have h := stressHeldCount (n := n) (by omega)
  omega

end FullTable

namespace FlagStarRows

section Raw

variable {D S O U A L B R J H E M Y : Type*} [Fintype D] [Fintype S] [Fintype O] [Fintype U]
  [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J] [Fintype Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n q p v d : ℕ}

/-- On a rewritten chart, all actual positions of an arbitrary fixed
issued table are tested together. The embedding only selects and reorders
physical vertices and need not contain a basis. -/
theorem rewrittenFullMetricChart (hn : 2 ≤ n) (hq : q = (n-1).choose 2)
    (ord : Fin v ≃ RegisteredNames O A B J) (e : Fin d ≃ RegisteredInputs L R U J)
    (w : JointNumberSpace O U A L B R) (f : Y → Fin v) (row : Fin q → Matrix Y Y ℝ)
    (hrow : ∀ i, (row i).IsSymm) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (center : M) (act : S → Prop) (base : ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (fun j => base j i)) (ρ : S → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ D ⊕ S) (g : E → Matrix (Fin n) (Fin n) ℝ)
    (hgs : ∀ x, (g x).IsSymm) (hg : ContDiffOn ℝ ∞ g (extChartAt I center).target)
    (hpos : ∀ x ∈ (extChartAt I center).target, (g x).PosDef) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x ∈ rewriteOpen (I := I) center act ρ,
      let P := realSparseMaterialColumns ord w (fixedFirsts atlas coords f₀ center act base ρ b names (t,x))
      let A := actualRows (P.submatrix id f) row
      g x ∉ Submodule.span ℝ (range A) ∧ ∃ Q : Matrix (Fin n) (Fin n) ℝ,
        Q.IsSymm ∧ Q ≠ 0 ∧ realMetricPair (g x) Q = 1 ∧ ∀ i, realMetricPair (A i) Q = 0 := by
  let V := rewriteOpen (I := I) center act ρ
  let F := fixedFirsts atlas coords f₀ center act base ρ b names
  let X := fun z : (Fin p → ℝ) × E => rawElementaryMatrix e (F z)
  let C := physicalCoefficientColumns e ord w
  have hh := fixedFirsts_regular atlas coords f₀ hf center act base hb ρ hρ b names
  have hr := (rawElementaryMatrix (n := n) e).contDiff.comp_contDiffOn hh.2.1
  have hsub (t : Fin p → ℝ) (x : E) (hx : x ∈ V) : Surjective (fderiv ℝ (fun u => X (u,x)) t) := by
    have hd := (hh.2.1.contDiffAt ((isOpen_univ.prod hh.1).mem_nhds
      (show (t,x) ∈ univ ×ˢ V from ⟨mem_univ _,hx⟩))).differentiableAt (by simp)
    have hsl : DifferentiableAt ℝ (fun u => F (u,x)) t :=
      DifferentiableAt.comp (g := F) (f := fun u : Fin p → ℝ => (u,x)) t hd
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
    have he := ((rawElementaryMatrix (n := n) e).hasFDerivAt.comp t hsl.hasFDerivAt).fderiv
    change Surjective (fderiv ℝ (fun u => rawElementaryMatrix e (F (u,x))) t)
    rw [show fderiv ℝ (fun u => rawElementaryMatrix e (F (u,x))) t = _ from he]
    exact (rawElementaryMatrix_onto e).comp (hh.2.2 t x hx)
  have hdim : Module.finrank ℝ E = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have hnul := fullMeasuredMetric_projection_null (C.submatrix id f) row hrow V hh.1 g hgs
    (hg.mono inter_subset_left) (fun x hx => hpos x hx.1) X hr hsub (by rw [hdim]; exact heldFullMetricBill hn hq)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnul] with t ht
  intro x hx P rows
  have heq : X (t,x)*C.submatrix id f = P.submatrix id f := by
    change (X (t,x)*C).submatrix id f = _
    rw [show X (t,x)*C = P from rawElementary_physicalColumns e ord w (F (t,x))]
  have hout : g x ∉ Submodule.span ℝ (range rows) := by
    apply metricOutsideSpan_of_full_combinations
    intro u hu
    apply ht
    exact ⟨(t,x),⟨⟨mem_univ _,hx⟩,u,by rwa [heq]⟩,rfl⟩
  exact ⟨hout,exists_realMetricStress_of_outside_span rows
    (fun i => congruence_symmetric _ _ (hrow i)) (g x) (hgs x) hout⟩

end Raw

section Global

variable {I₀ U V K M E H : Type*} [Fintype I₀] [Fintype U] [Fintype V] [Countable K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n d q v p : ℕ}

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

/-- Original full-source metric and the actual q held rows at the
material point and in the prescribed chart basis. Both the line and bank
patterns are determined by the point on the same chosen tuple. -/
def measuredMetricSeparation (pos : 0 < n) (w : CharacterNumbers n U V (Bank n))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (g : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  let o := activeLine ρ x
  let en := fun a => θ a x = 0
  let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
  let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ (activeSupply o (fun a => ¬ en a)) raw
  let fields := characterPhysicalFields w (fun j => atoms (names j))
  let P := (basisFirstMatrix b (fun i => intrinsicScalarFirst (I := I) (fields i) x)).submatrix id f
  let rows := actualRows P B
  g ∉ Submodule.span ℝ (range rows) ∧
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm ∧ Q ≠ 0 ∧ realMetricPair g Q = 1 ∧
      ∀ i, realMetricPair (rows i) Q = 0

/-- One raw material choice works for every prescribed countable member,
including a dense menu of actual integer characters with their attached
shifts and all chosen cutoff candidates. No support of a combination is
examined. -/
theorem ae_fullMaterialPrescribedMetric (pos : 0 < n) (hn : 2 ≤ n) (hq : q = (n-1).choose 2)
    (ord : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (input : Fin d ≃ Original n (I₀ ⊕ Edge (oldIncidence pos)) V U)
    (w : K → CharacterNumbers n U V (Bank n))
    (layout : K → Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : K → Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : K → OldLine n → M → ℝ) (θ : K → Fin 2 → M → ℝ)
    (hρ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ k i)) (hθ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ k i))
    (hθ₀ : ∀ k a x, 0 ≤ θ k a x) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (metric : atlas.centers → E → Matrix (Fin n) (Fin n) ℝ)
    (hgs : ∀ c x, (metric c x).IsSymm) (hg : ∀ c : atlas.centers, ContDiffOn ℝ ∞ (metric c) (extChartAt I (c : M)).target)
    (hpos : ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target, (metric c x).PosDef) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ k : K, ∀ center : atlas.centers, ∀ x : M,
      ∀ hx : x ∈ (extChartAt I (center : M)).source, measuredMetricSeparation (I := I) pos (w k)
        (layout k) (c k) name (ρ k) (θ k) (affineGlobalField atlas f₀ (coords t)) x
        (materialChartBasis b hx) (metric center (extChartAt I (center : M) x)) := by
  classical
  let Prog := (K × atlas.centers) × Option (OldLine n) × (Fin 2 → Bool)
  let cut := fun k => slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) (ρ k) (θ k)
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let g := physicalWeights (n := n) (I₀ := I₀) (U := U) (V := V)
  let base (k : K) := slotBase (E := E) (layout k) (c k) g (w k)
  have hbase (k : K) (s : Supplies pos) : ContDiff ℝ ∞ (fun j : ScalarJets (Original n I₀ V U) E => base k j s) :=
    (slotBase_smooth (layout k) (c k) g physicalWeights_smooth s).comp (contDiff_const.prodMk contDiff_id)
  have hcut (k : K) (s : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut k s) := by
    rcases s with i | ⟨a,j⟩
    · exact hρ k i.val.1
    · exact hθ k a
  let f (o : Option (OldLine n)) :=
    vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
  let active (o : Option (OldLine n)) (bits : Fin 2 → Bool) :=
    activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬ bits a = true)
  let B (k : K) (o : Option (OldLine n)) (bits : Fin 2 → Bool) :=
    fundedSquares (layout k) (fun a => bits a = true) (keptScale (c k) o) (name.trans (fullEquiv o))
  have hB (k : K) (o : Option (OldLine n)) (bits : Fin 2 → Bool) (i : Fin q) : (B k o bits i).IsSymm := by
    ext u v
    exact mul_comm _ _
  let read := fun k center o bits =>
    fixedFirsts atlas coords f₀ center (active o bits) (base k) (cut k) b names
  let Y := fun k center o bits (z : (Fin p → ℝ) × E) =>
    realSparseMaterialColumns (ord.trans channel) (w k) (read k center o bits z)
  let row := fun k center o bits z =>
    actualRows ((Y k center o bits z).submatrix id (fun j => ord.symm (f o j))) (B k o bits)
  have each (j : Prog) : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      ∀ y ∈ rewriteOpen (I := I) (j.1.2 : M) (active j.2.1 j.2.2) (cut j.1.1),
      let R := row j.1.1 (j.1.2 : M) j.2.1 j.2.2 (t,y)
      metric j.1.2 y ∉ Submodule.span ℝ (range R) ∧
        ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm ∧ Q ≠ 0 ∧ realMetricPair (metric j.1.2 y) Q = 1 ∧
          ∀ i, realMetricPair (R i) Q = 0 :=
    rewrittenFullMetricChart hn hq (ord.trans channel) input (w j.1.1) (fun a => ord.symm (f j.2.1 a))
      (B j.1.1 j.2.1 j.2.2) (hB _ _ _) atlas coords f₀ hf (j.1.2 : M) (active j.2.1 j.2.2)
      (base j.1.1) (hbase _) (cut j.1.1) (hcut _) b names (metric j.1.2) (hgs _) (hg _) (hpos _)
  filter_upwards [ae_all_iff.mpr each] with t ht
  intro k center x hx
  let o := activeLine (ρ k) x
  let en := fun a => θ k a x = 0
  let bits := fun a => decide (en a)
  have hen : (fun a => bits a = true) = en := by funext a; simp [bits]
  have ha : active o bits = activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o
      (fun a => ¬ en a) := by
    unfold active
    congr 1
    exact congrArg (fun z : Fin 2 → Prop => fun a => ¬ z a) hen
  let j : Prog := ((k,center),(o,bits))
  let y := extChartAt I (center : M) x
  have hy : y ∈ rewriteOpen (I := I) (center : M) (active o bits) (cut k) := by
    rw [ha]
    exact activeSupply_at (ρ k) (θ k) (hθ₀ k) (center : M) x hx
  have h := ht j y hy
  let raw := affineGlobalField atlas f₀ (coords t)
  let atoms := effectiveAtoms (layout k) (c k) (physicalWeights (w k)) (ρ k) (θ k) (active o bits) raw
  let fields := characterPhysicalFields (w k) (fun i => atoms (names i))
  let P := basisFirstMatrix (materialChartBasis b hx) (fun i => intrinsicScalarFirst (I := I) (fields i) x)
  have he : Y k (center : M) o bits (t,y) = P.submatrix id ord :=
    physical_effective_table pos atlas coords f₀ hf (layout k) (c k) (w k) (ρ k) (θ k) (hρ k) (hθ k)
      (active o bits) (center : M) t x hx b ord
  have hP : (Y k (center : M) o bits (t,y)).submatrix id (fun i => ord.symm (f o i)) =
      P.submatrix id (f o) := by
    rw [he]
    ext u v
    exact congrArg (fun t : PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)) => P u t)
      (ord.apply_symm_apply (f o v))
  dsimp only [row,j] at h
  rw [hP] at h
  simpa only [measuredMetricSeparation,P,fields,atoms,raw,o,ha,B,bits,decide_eq_true_eq,en,
    f,g,names,y] using h

/-- The rows in this statement are the differentials of the issued
global scalar functions, evaluated on the actual tangent basis. -/
def scalarMetricSeparation {pos : 0 < n} (name : Fin q ≃ FullPositions n pos I₀)
    (F : FullPositions n pos I₀ → M → ℝ) (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (g : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  let row := fun i => Funded.covectorSquare (fun j => intrinsicScalarFirst (I := I) (F (name i)) x (b j))
  g ∉ Submodule.span ℝ (range row) ∧
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm ∧ Q ≠ 0 ∧ realMetricPair g Q = 1 ∧
      ∀ i, realMetricPair (row i) Q = 0

/-- The full contraction test transfers from the sampled columns to the
issued scalar rows entry by entry, including the old intervention and
each disabled bank. Equality of their zero sets alone would not imply
this fixed-right-side assertion. -/
theorem prescribedMetricStress_on_cutoffs (pos : 0 < n) (w : CharacterNumbers n U V (Bank n))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hnρ : ∀ l y, 0 ≤ ρ l y)
    (hd : ∀ l k, l ≠ k → Disjoint (tsupport (ρ l)) (tsupport (ρ k)))
    (hn : ∀ a y, 0 ≤ θ a y) (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (g : Matrix (Fin n) (Fin n) ℝ) :
    let G := characterPhysicalFields w (fun i => raw (.inl i))
    let supp := fun j => raw (.inr (.inl j))
    let bank := fun a j => raw (.inr (.inr (a,j)))
    measuredMetricSeparation (I := I) pos w layout c name ρ θ raw x b g →
    scalarMetricSeparation (I := I) name (scalar layout c G ρ supp θ bank) x b g := by
  intro G supp bank htest
  let o := activeLine ρ x
  let en a := θ a x = 0
  let f := vertexEmbedding (inc := oldIncidence pos) (I₀ := I₀) (Q := Quints n) (T := Triples n) (m := colors n) o
  let S := starFields o c G ρ supp
  let fields := rewrittenFundedFields layout S θ bank
  let α := fun i => intrinsicScalarFirst (I := I) (fields i) x
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let T := effectiveAtoms layout c (physicalWeights w) ρ θ (activeSupply o (fun a => ¬ en a)) raw
  let F := characterPhysicalFields w (fun i => T (names i))
  let P := (basisFirstMatrix b (fun i => intrinsicScalarFirst (I := I) (F i) x)).submatrix id f
  let Vertex := FundingVertex (Kept o) (RetainedPlanePoint n) (I₀ ⊕ Moved (oldIncidence pos) o)
    (Quints n) (Triples n) (colors n)
  let r (i : Fin q) : Vertex → ℝ :=
    tableFirst layout en (old (keptScale c o)) (fallback (keptScale c o)) ((name.trans (fullEquiv o)) i)
  let issued := scalar layout c G ρ supp θ bank
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hraw (.inl j))
  have hS := starFields_smooth o c G ρ supp hG hρ (fun i => hraw (.inr (.inl i)))
  have hcol (i) (hi : live en i) : P.col i = (basisFirstMatrix b α).col i := by
    have he := live_material_potentials pos w layout c ρ θ o en raw i hi
    exact congrArg (fun φ => fun k => intrinsicScalarFirst (I := I) φ x (b k)) he
  have hfirst (i : Fin q) : intrinsicScalarFirst (I := I) (issued (name i)) x = linearMaterialFirst (r i) α :=
    (scalar_first_on_graph_of_cutoffs layout c G ρ supp θ bank hρ hnρ hd hG (fun _ => hraw _) x (name i)).trans
      (rewrittenFundedScalar_first layout (keptScale c o) S θ bank hS hθ (fun _ _ => hraw _) hn x
        ((name.trans (fullEquiv o)) i))
  have hread (i : Fin q) : P.mulVec (r i) = fun k => intrinsicScalarFirst (I := I) (issued (name i)) x (b k) := by
    funext k
    calc
      (P.mulVec (r i)) k = ((basisFirstMatrix b α).mulVec (r i)) k := by
        change (∑ j : Vertex,P k j * r i j) = ∑ j : Vertex,basisFirstMatrix b α k j * r i j
        apply Finset.sum_congr rfl
        intro j _
        by_cases hl : live en j
        · exact congrArg (fun z => z * r i j) (congrFun (hcol j hl) k)
        · have hz : r i j = 0 := first_zero_outside_live layout en (keptScale c o) _ j hl
          simp only [hz,mul_zero]
      _ = linearMaterialFirst (r i) α (b k) := basisFirstMatrix_mulVec b α (r i) k
      _ = _ := (DFunLike.congr_fun (hfirst i) (b k)).symm
  let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
  have he : actualRows P B = fun i => Funded.covectorSquare
      (fun k => intrinsicScalarFirst (I := I) (issued (name i)) x (b k)) := by
    funext i
    change evaluate P (Funded.covectorSquare (r i)) = _
    exact (Incidence.LargeSupport.FundedMaterial.evaluate_square (V := Vertex) P (r i)).trans
      (congrArg Funded.covectorSquare (hread i))
  change g ∉ Submodule.span ℝ (range (actualRows P B)) ∧
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm ∧ Q ≠ 0 ∧ realMetricPair g Q = 1 ∧
      ∀ i, realMetricPair (actualRows P B i) Q = 0 at htest
  rw [he] at htest
  exact htest

/-- A geometric flag program supplies the same cutoff properties. -/
theorem prescribedMetricStress_on_scalarProgram (pos : 0 < n) (w : CharacterNumbers n U V (Bank n))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (hn : ∀ a y, 0 ≤ θ a y) (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (g : Matrix (Fin n) (Fin n) ℝ) :
    let G := characterPhysicalFields w (fun i => raw (.inl i))
    let supp := fun j => raw (.inr (.inl j))
    let bank := fun a j => raw (.inr (.inr (a,j)))
    MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf →
    measuredMetricSeparation (I := I) pos w layout c name ρ θ raw x b g →
    scalarMetricSeparation (I := I) name (scalar layout c G ρ supp θ bank) x b g := by
  intro G supp bank prog
  exact prescribedMetricStress_on_cutoffs pos w layout c name ρ θ hθ prog.smooth
    (fun l y => (prog.range l ⟨y,rfl⟩).1) prog.disjoint hn raw hraw x b g

/-- The metric detector is obtained on the same conull raw event as all
the fixed candidates. A subsequent election of an admissible flag
program can choose its cutoff witness from this menu. -/
theorem ae_issuedPrescribedMetricStress (pos : 0 < n) (hn : 2 ≤ n) (hq : q = (n-1).choose 2)
    (ord : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (input : Fin d ≃ Original n (I₀ ⊕ Edge (oldIncidence pos)) V U)
    (w : K → CharacterNumbers n U V (Bank n))
    (layout : K → Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : K → Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : K → OldLine n → M → ℝ) (θ : K → Fin 2 → M → ℝ)
    (hρ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ k i)) (hθ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ k i))
    (hθ₀ : ∀ k a x, 0 ≤ θ k a x) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (metric : atlas.centers → E → Matrix (Fin n) (Fin n) ℝ)
    (hgs : ∀ c x, (metric c x).IsSymm) (hg : ∀ c : atlas.centers, ContDiffOn ℝ ∞ (metric c) (extChartAt I (c : M)).target)
    (hpos : ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target, (metric c x).PosDef) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ k : K,
      let raw := affineGlobalField atlas f₀ (coords t)
      let G := characterPhysicalFields (w k) (fun i => raw (.inl i))
      let F := scalar (layout k) (c k) G (ρ k) (fun j => raw (.inr (.inl j))) (θ k)
        (fun a j => raw (.inr (.inr (a,j))))
      ∀ sf, MaterialFlagProgram (I := I) (pointShift (c k)) (originalFields G) (ρ k) sf →
        ∀ center : atlas.centers, ∀ x : M, ∀ hx : x ∈ (extChartAt I (center : M)).source,
          scalarMetricSeparation (I := I) name F x (materialChartBasis b hx)
            (metric center (extChartAt I (center : M) x)) := by
  filter_upwards [ae_fullMaterialPrescribedMetric pos hn hq ord input w layout c name ρ θ hρ hθ hθ₀
    atlas coords f₀ hf b metric hgs hg hpos] with t ht
  intro k raw G F sf prog center x hx
  exact prescribedMetricStress_on_scalarProgram pos (w k) (layout k) (c k) name (ρ k) sf (θ k)
    (hθ k) (hθ₀ k) raw (fun i => (hf i).add (finiteJetField_contMDiff atlas (coords t) i))
    x (materialChartBasis b hx) _ prog (ht k center x hx)

end Global

end FlagStarRows

end CriticalEmbedding.Coefficients
