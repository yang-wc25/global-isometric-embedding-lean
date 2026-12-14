import CriticalEmbedding.Endpoint.CubicPrimaryMean
import CriticalEmbedding.Convergence.PhysicalMixedFourierRemainder

/-! Locate the two actual velocity slots of each selected quadratic
source. Their labels determine the support of the word before any phase
quotient. A shared ray for two different slots remains a separate term. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "SourceRow" => (Letter →₀ ℤ)

private theorem real_pair_at_nonzero {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {W : QuarticWeight n M} {tab : WeightCarrierTable W}
    (K : LiftedWeightCarriers tab SourceRow) (zero : W.mean = 0)
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (z u v : CriticalEmbedding.E n)
    (m : SourceRow) (hit : foldedIntegerSource (-physicalGramCoefficients K K e z u v) m ≠ 0) :
    ∃ i j : Fin W.count,
      realVelocityCoefficients tab e z u (some i) ≠ 0 ∧
      realVelocityCoefficients tab e z v (some j) ≠ 0 ∧
      (m = K.label i - K.label j ∨ m = K.label i + K.label j ∨
       -m = K.label i - K.label j ∨ -m = K.label i + K.label j) := by
  classical
  by_contra absent
  let G := physicalGramCoefficients K K e z u v
  have vanish (t : SourceRow) (orient : t = m ∨ t = -m) : G.1 t = 0 ∧ G.2 t = 0 := by
    apply physicalGram_zero_of_no_resonance K K e z u v t
    intro a b left right
    cases a with
    | none => exact (left (realVelocityCoefficients_none_of_zero_mean tab zero e z u)).elim
    | some i =>
      cases b with
      | none => exact (right (realVelocityCoefficients_none_of_zero_mean tab zero e z v)).elim
      | some j =>
        rcases orient with h | h
        · exact ⟨fun r ↦ absent ⟨i,j,left,right,Or.inl (h.symm.trans r)⟩,
            fun r ↦ absent ⟨i,j,left,right,Or.inr (Or.inl (h.symm.trans r))⟩⟩
        · exact ⟨fun r ↦ absent ⟨i,j,left,right,Or.inr (Or.inr (Or.inl (h.symm.trans r)))⟩,
            fun r ↦ absent ⟨i,j,left,right,Or.inr (Or.inr (Or.inr (h.symm.trans r)))⟩⟩
  obtain ⟨a,b⟩ := vanish m (Or.inl rfl)
  obtain ⟨c,d⟩ := vanish (-m) (Or.inr rfl)
  apply hit
  change foldedIntegerSource (-G) m = 0
  simp [foldedIntegerSource,a,b,c,d]

def sampledDoubleRow {N : ℕ} (i : Fin N) : SourceRow :=
  Finsupp.single (Sum.inl i.val : Letter) 2

private theorem sampled_pair_support {N : ℕ} (i j : Fin N) (different : i ≠ j) :
    let a := (Sum.inl i.val : Letter)
    let b := (Sum.inl j.val : Letter)
    (sampledPrimaryLabel i - sampledPrimaryLabel j).support = {a,b} ∧
    (sampledPrimaryLabel i + sampledPrimaryLabel j).support = {a,b} := by
  intro a b
  have ne : a ≠ b := fun e ↦ different (Fin.ext (Sum.inl.inj e))
  change ((Finsupp.single a 1 - Finsupp.single b 1 : SourceRow).support = {a,b}) ∧
    ((Finsupp.single a 1 + Finsupp.single b 1 : SourceRow).support = {a,b})
  constructor <;> ext k
  all_goals
    by_cases ha : k = a
    · subst k
      simp [Finsupp.mem_support_iff,Finsupp.single_apply,ne,Ne.symm ne]
    by_cases hb : k = b
    · subst k
      simp [Finsupp.mem_support_iff,Finsupp.single_apply,ne,Ne.symm ne]
    simp [Finsupp.mem_support_iff,Finsupp.single_apply,ha,hb,Ne.symm ha,Ne.symm hb]

private theorem sampled_pair_label {N : ℕ} (i j : Fin N) {m : SourceRow} (nz : m ≠ 0)
    (one : m = sampledPrimaryLabel i - sampledPrimaryLabel j ∨
        m = sampledPrimaryLabel i + sampledPrimaryLabel j ∨
        -m = sampledPrimaryLabel i - sampledPrimaryLabel j ∨
        -m = sampledPrimaryLabel i + sampledPrimaryLabel j) :
    (i = j ∧ (m = sampledDoubleRow i ∨ m = -sampledDoubleRow i) ∧ m.support.card = 1) ∨
    (i ≠ j ∧ m.support = {(Sum.inl i.val : Letter),Sum.inl j.val} ∧ m.support.card = 2) := by
  have negS : (-m).support = m.support := by
    ext k
    simp only [Finsupp.mem_support_iff,Finsupp.neg_apply,ne_eq,neg_eq_zero]
  by_cases diag : i = j
  · subst j
    have twice : sampledPrimaryLabel i + sampledPrimaryLabel i = sampledDoubleRow i := by
      ext k
      simp only [sampledPrimaryLabel,sampledDoubleRow,Finsupp.add_apply,Finsupp.single_apply]
      split <;> norm_num
    have orient : m = sampledDoubleRow i ∨ m = -sampledDoubleRow i := by
      rw [sub_self,twice] at one
      rcases one with h | h | h | h
      · exact (nz h).elim
      · exact Or.inl h
      · exact (nz (neg_eq_zero.mp h)).elim
      · exact Or.inr ((neg_neg m).symm.trans (congrArg Neg.neg h))
    refine Or.inl ⟨rfl,orient,?_⟩
    have unit : (sampledDoubleRow i).support = {(Sum.inl i.val : Letter)} := by
      ext k
      simp [sampledDoubleRow,Finsupp.mem_support_iff,Finsupp.single_apply,eq_comm]
    rcases orient with h | h
    · rw [h,unit,Finset.card_singleton]
    · have pos : -m = sampledDoubleRow i := by rw [h,neg_neg]
      rw [← negS,pos,unit,Finset.card_singleton]
  have ne : (Sum.inl i.val : Letter) ≠ Sum.inl j.val := fun e ↦ diag (Fin.ext (Sum.inl.inj e))
  obtain ⟨minus,plus⟩ := sampled_pair_support i j diag
  have support : m.support = {(Sum.inl i.val : Letter),Sum.inl j.val} := by
    rcases one with h | h | h | h
    · rw [h,minus]
    · rw [h,plus]
    · rw [← negS,h,minus]
    · rw [← negS,h,plus]
  exact Or.inr ⟨diag,support,by rw [support]; simp [ne]⟩

variable {n : ℕ} {idx M : Type*} [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    (L : MixedPhysicalSite Letter idx n M) (U : MixedPhysicalWeight Letter n M)

/-- Both slots are active at the point where the folded coefficient
is nonzero. The diagonal gives precisely a signed double. Off the
diagonal both distinct letters occur and neither can cancel. -/
theorem sampled_quadratic_pair (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (o : idx) (z u v : CriticalEmbedding.E n) (m : SourceRow) (nz : m ≠ 0)
    (read : foldedIntegerSource (L.forcing U U U 0 o u v z) m ≠ 0) :
    let tab := WeightCarrierTable.integer U.weight U.label (L.phase o) (L.wavelength o)
    ∃ i j : Fin U.weight.count,
      realVelocityCoefficients tab (L.chart o) z u (some i) ≠ 0 ∧
      realVelocityCoefficients tab (L.chart o) z v (some j) ≠ 0 ∧
      (m = U.label i - U.label j ∨ m = U.label i + U.label j ∨
        -m = U.label i - U.label j ∨ -m = U.label i + U.label j) ∧
      ((i = j ∧ (m = sampledDoubleRow i ∨ m = -sampledDoubleRow i) ∧ m.support.card = 1) ∨
       (i ≠ j ∧ m.support = {(Sum.inl i.val : Letter),Sum.inl j.val} ∧ m.support.card = 2)) := by
  intro tab
  obtain ⟨i,j,left,right,word⟩ := real_pair_at_nonzero (U.carriers (L.phase o) (L.wavelength o))
    zero (L.chart o) z u v m read
  refine ⟨i,j,left,right,word,sampled_pair_label i j nz ?_⟩
  rw [← named]
  exact word

/-- Every elected row has the stated pair on the same patch and
the actual position belongs to both original placement bodies. No
equality between a selected orientation and a positive double is assumed. -/
theorem selected_quadratic_pair (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    {o : idx} {O : Set (CriticalEmbedding.E n)} {P : Finset Letter} {m : SourceRow}
    (selected : m ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 o)) :
    ∃ z ∈ O, ∃ u v, foldedIntegerSource (L.forcing U U U 0 o u v z) m ≠ 0 ∧
      ∃ i j : Fin U.weight.count,
        (L.chart o).symm z ∈ (L.chart (cover.source i)).symm '' cover.body i ∧
        (L.chart o).symm z ∈ (L.chart (cover.source j)).symm '' cover.body j ∧
        ((i = j ∧ (m = sampledDoubleRow i ∨ m = -sampledDoubleRow i) ∧ m.support.card = 1) ∨
         (i ≠ j ∧ m.support = {(Sum.inl i.val : Letter),Sum.inl j.val} ∧ m.support.card = 2)) := by
  obtain ⟨nz,_,_,z,hz,u,v,read⟩ := selectedReturnWordSet_spec selected
  obtain ⟨i,j,left,right,_,pair⟩ := sampled_quadratic_pair L U zero named o z u v m nz read
  let tab := WeightCarrierTable.integer U.weight U.label (L.phase o) (L.wavelength o)
  have place (a : Fin U.weight.count) (w : CriticalEmbedding.E n)
      (active : realVelocityCoefficients tab (L.chart o) z w (some a) ≠ 0) :
      (L.chart o).symm z ∈ (L.chart (cover.source a)).symm '' cover.body a := by
    by_contra off
    apply active
    apply realVelocityCoefficients_zero_off_support
    rintro (hit | hit)
    · exact off (cover.realBody a hit)
    · exact off (cover.imagBody a hit)
  exact ⟨z,hz,u,v,read,i,j,place i u left,place j v right,pair⟩

/-- Collinearity is decided on the entire cell. A single point where
all letters lie on a common ray is enough to remove a word from the
noncollinear family. -/
def hasCommonPhaseRay (o : idx) (O : Set (CriticalEmbedding.E n)) (m : SourceRow) : Prop :=
  ∃ z ∈ O, ∃ ξ : StrongDual ℝ (CriticalEmbedding.E n), ∀ k ∈ m.support,
    ∃ c : ℝ, fderiv ℝ (L.phase o k) z = c • ξ

/-- A two-letter word with no common ray has genuinely independent
phase differentials at every point of the patch, including its boundary. -/
theorem selected_quadratic_independent (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    {o : idx} {O : Set (CriticalEmbedding.E n)} {P : Finset Letter} {m : SourceRow}
    (selected : m ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 o))
    (two : m.support.card ≠ 1) (separate : ¬ hasCommonPhaseRay L o O m) :
    ∃ i j : Fin U.weight.count, i ≠ j ∧ m.support = {(Sum.inl i.val : Letter),Sum.inl j.val} ∧
      ∀ z ∈ O, ∀ a b : ℝ, a • fderiv ℝ (L.phase o (.inl i.val)) z +
        b • fderiv ℝ (L.phase o (.inl j.val)) z = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨_,_,_,_,_,i,j,_,_,pair⟩ := selected_quadratic_pair L U cover zero named selected
  rcases pair with diag | ⟨ne,support,_⟩
  · exact (two diag.2.2).elim
  refine ⟨i,j,ne,support,?_⟩
  intro z hz a b relation
  let p := fderiv ℝ (L.phase o (.inl i.val)) z
  let q := fderiv ℝ (L.phase o (.inl j.val)) z
  change a • p + b • q = 0 at relation
  have no (ξ : StrongDual ℝ (CriticalEmbedding.E n)) (c d : ℝ)
      (first : p = c • ξ) (second : q = d • ξ) : False := by
    refine separate ⟨z,hz,ξ,?_⟩
    intro k hk
    rw [support,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨c,first⟩
    · exact ⟨d,second⟩
  constructor
  · by_contra ha
    refine no q (a⁻¹*(-b)) 1 ?_ (one_smul ℝ q).symm
    have scale : a • p = (-b) • q :=
      (eq_neg_of_add_eq_zero_left relation).trans (neg_smul b q).symm
    exact (inv_smul_smul₀ ha p).symm.trans
      ((congrArg (fun v ↦ a⁻¹ • v) scale).trans (mul_smul a⁻¹ (-b) q).symm)
  · by_contra hb
    refine no p 1 (b⁻¹*(-a)) (one_smul ℝ p).symm ?_
    have scale : b • q = (-a) • p :=
      (eq_neg_of_add_eq_zero_right relation).trans (neg_smul a p).symm
    exact (inv_smul_smul₀ hb q).symm.trans
      ((congrArg (fun v ↦ b⁻¹ • v) scale).trans (mul_smul b⁻¹ (-a) p).symm)

/-- Reorient the selected single support for the ordinary solver.
This leaves the complete real term unchanged at every observer,
including observers different from the selecting chart. -/
theorem selected_quadratic_double (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    {o : idx} {O : Set (CriticalEmbedding.E n)} {P : Finset Letter} {m : SourceRow}
    (selected : m ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 o))
    (single : m.support.card = 1) :
    ∃ i : Fin U.weight.count, (m = sampledDoubleRow i ∨ m = -sampledDoubleRow i) ∧
      (∃ z ∈ O, (L.chart o).symm z ∈ (L.chart (cover.source i)).symm '' cover.body i ∧
        ∃ u v, foldedIntegerSource (L.forcing U U U 0 o u v z) (sampledDoubleRow i) ≠ 0) ∧
      ∀ (b : idx) (u v z : CriticalEmbedding.E n) (θ : SourceRow →+ ℝ),
        let f := L.forcing U U U 0 b u v z
        (Complex.exp ((θ m:ℂ)*Complex.I)*foldedIntegerSource f m).re =
          (Complex.exp ((θ (sampledDoubleRow i):ℂ)*Complex.I)*
            foldedIntegerSource f (sampledDoubleRow i)).re := by
  obtain ⟨z,hz,u,v,read,i,j,place,_,pair⟩ := selected_quadratic_pair L U cover zero named selected
  rcases pair with ⟨_,orient,_⟩ | ⟨_,_,bad⟩
  · refine ⟨i,orient,⟨z,hz,place,u,v,?_⟩,?_⟩
    · rcases orient with e | e
      · rw [e] at read
        exact read
      · rw [e,foldedIntegerSource_neg] at read
        intro off
        exact read (by rw [off,map_zero])
    intro b x y t θ f
    rcases orient with e | e
    · rw [e]
    · rw [← integerRealTerm_fold,← integerRealTerm_fold,e,neg_neg,add_comm]
  · omega

open scoped Classical in
/-- Exact three-way split on the original cell palette. No coefficient
is discarded. In particular a collinear two-slot word remains in the
second sum even if it cannot be passed to a mixed inverse. -/
theorem quadratic_source_decomposition (cover : MixedPrimaryCover L U) (o : idx)
    {O Q : Set (CriticalEmbedding.E n)} (inside : O ⊆ Q)
    (z : CriticalEmbedding.E n) (hz : z ∈ O) (u v : CriticalEmbedding.E n) (θ : SourceRow →+ ℝ) :
    let P := fourierCellPrimaryPalette L U cover o Q
    let f := L.forcing U U U 0 o
    let chosen := selectedReturnWordSet P 2 O f
    let pairs := chosen.filter (fun m ↦ m.support.card ≠ 1)
    let term := fun m ↦ (Complex.exp ((θ m:ℂ)*Complex.I)*foldedIntegerSource (f u v z) m).re
    trigRealize θ (f u v z) = (f u v z).1 0 +
      ((∑ m ∈ chosen.filter (fun m ↦ m.support.card = 1), term m) +
        ((∑ m ∈ pairs.filter (hasCommonPhaseRay L o O), term m) +
         (∑ m ∈ pairs.filter (fun m ↦ ¬ hasCommonPhaseRay L o O m), term m))) := by
  intro P f chosen pairs term
  have words (y : CriticalEmbedding.E n) (hy : y ∈ O) (s t : CriticalEmbedding.E n) :
      IntegerTableOn P 2 (f s t y) := by
    have hit (a : Fin U.weight.count)
        (active : (L.chart o).symm y ∈ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a)) :
        U.label a ∈ integerPrimaryWords P 1 := by
      have body := active.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
      have mem : cover.primary a ∈ P :=
        Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,inside hy,body⟩,rfl⟩
      exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P _).2
        (Or.inr ⟨cover.primary a,mem,cover.label a⟩))
    let K := U.carriers (L.phase o) (L.wavelength o)
    exact (physicalGram_integerTableOn K K P 1 1 (L.chart o) y s t
      (grid_velocities L U P 1 o y hit s) (grid_velocities L U P 1 o y hit t)).neg
  rw [Finset.sum_filter_add_sum_filter_not pairs (hasCommonPhaseRay L o O) term]
  unfold pairs
  rw [Finset.sum_filter_add_sum_filter_not chosen (fun m ↦ m.support.card = 1) term]
  exact trigRealize_selectedReturnWordSet P 2 O f words θ z hz u v

#print axioms sampled_quadratic_pair
#print axioms selected_quadratic_pair
#print axioms selected_quadratic_independent
#print axioms selected_quadratic_double
#print axioms quadratic_source_decomposition

end CriticalEmbedding.Convergence
end
