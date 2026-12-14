import CriticalEmbedding.Feedback.ObservedSlot

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing
open scoped Classical ContDiff Topology BigOperators

variable {n : ℕ} {M L : Type*} [Fintype L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Letter" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

/-- The two ordered coefficients at a positive doubled primary letter. -/
def registeredActualDoubleCos {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (x y : Y × Y) : ℝ := (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2

def registeredActualDoubleSin {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (x y : Y × Y) : ℝ := (inner ℝ x.2 y.1+inner ℝ x.1 y.2)/2

/-- Even with a nonzero mean, only the indicated ordered pair can
produce the positive double. Neither sign is a difference of two slots. -/
theorem registered_actual_double_unique (W : Weight) (named : W.label = sampledPrimaryLabel)
    (i : Fin W.weight.count) (φ : Letter → X → ℝ) («ω» : Letter → ℝ) :
    let m := Finsupp.single (Sum.inl i.val : Letter) (2:ℤ)
    let k := (W.carriers φ «ω»).slotLabel
    ∀ s t, k s-k t ≠ m ∧ (k s+k t = m ↔ s = some i ∧ t = some i) ∧
      k s-k t ≠ -m ∧ k s+k t ≠ -m := by
  intro m k
  have coord (s : Option (Fin W.weight.count)) :
      k s (Sum.inl i.val) = if s = some i then 1 else 0 := by
    cases s with
    | none =>
      change (0:ℤ) = _
      simp
    | some j =>
      change W.label j (Sum.inl i.val) = _
      by_cases eq : j = i
      · subst j
        simp [named,sampledPrimaryLabel]
      have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
      simp [named,sampledPrimaryLabel,Finsupp.single_apply,eq,ne,Ne.symm ne]
  have low (s) : 0 ≤ k s (Sum.inl i.val) := by
    rw [coord]
    split <;> norm_num
  have high (s) : k s (Sum.inl i.val) ≤ 1 := by
    rw [coord]
    split <;> norm_num
  have positive : m (Sum.inl i.val) = 2 := by simp [m]
  have negative : (-m) (Sum.inl i.val) = -2 := by simp [m]
  intro s t
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro eq
    have h := DFunLike.congr_fun eq (Sum.inl i.val)
    rw [Finsupp.sub_apply,positive] at h
    linarith only [h,high s,low t]
  · intro eq
    have h := DFunLike.congr_fun eq (Sum.inl i.val)
    rw [Finsupp.add_apply,positive] at h
    constructor
    · by_contra miss
      rw [coord s,if_neg miss] at h
      linarith only [h,high t]
    · by_contra miss
      rw [coord t,if_neg miss] at h
      linarith only [h,high s]
  · rintro ⟨rfl,rfl⟩
    change W.label i+W.label i = m
    rw [named]
    ext a
    simp only [sampledPrimaryLabel,m,Finsupp.add_apply,Finsupp.single_apply]
    split <;> norm_num
  · intro eq
    have h := DFunLike.congr_fun eq (Sum.inl i.val)
    rw [Finsupp.sub_apply,negative] at h
    linarith only [h,low s,high t]
  · intro eq
    have h := DFunLike.congr_fun eq (Sum.inl i.val)
    rw [Finsupp.add_apply,negative] at h
    linarith only [h,low s,low t]

/-- The actual order-two table contains one positive doubled entry and
no negative doubled entry before folding. No zero-mean hypothesis is used. -/
theorem registered_actual_double_raw (T : Site) (W V Z : Weight)
    (named : W.label = sampledPrimaryLabel) (i : Fin W.weight.count)
    (o : L) (z u v : X) :
    let m := Finsupp.single (Sum.inl i.val : Letter) (2:ℤ)
    let f := T.forcing W V Z 0 o u v z
    let slot := W.observedSlot (T.phase o) (T.wavelength o) (T.chart o) z
    f.1 m = -registeredActualDoubleCos (slot u i) (slot v i) ∧
    f.2 m = -registeredActualDoubleSin (slot u i) (slot v i) ∧
    f.1 (-m) = 0 ∧ f.2 (-m) = 0 := by
  classical
  intro m f slot
  let K := W.carriers (T.phase o) (T.wavelength o)
  let P := WeightCarrierTable.integer W.weight W.label (T.phase o) (T.wavelength o)
  let x := realVelocityCoefficients P (T.chart o) z u
  let y := realVelocityCoefficients P (T.chart o) z v
  let G := physicalGramCoefficients K K (T.chart o) z u v
  have uniq := registered_actual_double_unique W named i (T.phase o) (T.wavelength o)
  have avoid (s t) : K.slotLabel s-K.slotLabel t ≠ m := (uniq s t).1
  have keep (F : Option (Fin W.weight.count) → Option (Fin W.weight.count) → ℝ) :
      (∑ s, ∑ t, if K.slotLabel s+K.slotLabel t = m then F s t else 0) =
        F (some i) (some i) := by
    rw [Finset.sum_eq_single (some i)]
    · rw [Finset.sum_eq_single (some i)]
      · exact if_pos ((uniq _ _).2.1.mpr ⟨rfl,rfl⟩)
      · intro t _ miss
        exact if_neg fun eq => miss (((uniq _ _).2.1.mp eq).2)
      exact fun h => (h (Finset.mem_univ _)).elim
    · intro s _ miss
      apply Finset.sum_eq_zero
      intro t _
      exact if_neg fun eq => miss (((uniq _ _).2.1.mp eq).1)
    exact fun h => (h (Finset.mem_univ _)).elim
  have positive : G.1 m = registeredActualDoubleCos (x (some i)) (y (some i)) ∧
      G.2 m = registeredActualDoubleSin (x (some i)) (y (some i)) := by
    constructor <;>
      simp only [G,physicalGramCoefficients,trigGramCoefficients,Prod.fst_sum,Prod.snd_sum,
        Finsupp.finsetSum_apply,Finsupp.add_apply,Finsupp.single_apply] <;>
      simp only [Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity,
        Sum.elim_inl,Sum.elim_inr,Prod.fst_zero,Prod.snd_zero,inner_zero_left,inner_zero_right,
        avoid,if_false,sub_zero,zero_div,ite_self,add_zero,zero_add,Finset.sum_const_zero]
    · exact keep (fun s t => registeredActualDoubleCos (x s) (y t))
    · exact keep (fun s t => registeredActualDoubleSin (x s) (y t))
  have negative : G.1 (-m) = 0 ∧ G.2 (-m) = 0 :=
    physicalGram_zero_of_no_resonance K K (T.chart o) z u v (-m)
      (fun s t _ _ => ⟨Ne.symm (uniq s t).2.2.1,Ne.symm (uniq s t).2.2.2⟩)
  change (-G).1 m = -registeredActualDoubleCos (x (some i)) (y (some i)) ∧
    (-G).2 m = -registeredActualDoubleSin (x (some i)) (y (some i)) ∧
    (-G).1 (-m) = 0 ∧ (-G).2 (-m) = 0
  simp only [Prod.fst_neg,Prod.snd_neg,Finsupp.neg_apply,neg_inj,neg_eq_zero]
  exact ⟨positive.1,positive.2,negative.1,negative.2⟩

/-- Folding the original signed table keeps both actual quadratures.
The second slot has the sign required by the negative-sine convention. -/
theorem registered_actual_double_source (T : Site) (W V Z : Weight)
    (named : W.label = sampledPrimaryLabel) (i : Fin W.weight.count)
    (o : L) (z u v : X) :
    let m := Finsupp.single (Sum.inl i.val : Letter) (2:ℤ)
    let f := T.forcing W V Z 0 o u v z
    let slot := W.observedSlot (T.phase o) (T.wavelength o) (T.chart o) z
    (foldedIntegerSource f m).re = -registeredActualDoubleCos (slot u i) (slot v i) ∧
    (foldedIntegerSource f m).im = registeredActualDoubleSin (slot u i) (slot v i) := by
  intro m f slot
  obtain ⟨cosine,sine,otherCosine,otherSine⟩ := registered_actual_double_raw T W V Z named i o z u v
  dsimp only [foldedIntegerSource,f,m]
  rw [cosine,sine,otherCosine,otherSine]
  constructor <;> simp [Complex.mul_re,Complex.mul_im,slot]

/-- Every oriented selected double has this same explicit reading in
an arbitrary observer chart. The partition is the actual cell mask. -/
theorem registered_actual_double_entry {Cut : Type*} [Fintype Cut]
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ) (W : Weight)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (named : W.label = sampledPrimaryLabel) (a : Fin G.count) (i : Fin W.weight.count)
    (orient : mixedGridLabel G.labels a = Finsupp.single (Sum.inl i.val : Letter) (2:ℤ) ∨
      mixedGridLabel G.labels a = -Finsupp.single (Sum.inl i.val : Letter) (2:ℤ))
    (o : L) (z u v : X) (hz : z ∈ (site.chart o).target) :
    let T := site.withMaterialPhases phase wave
    let m := Finsupp.single (Sum.inl i.val : Letter) (2:ℤ)
    let carrier := materialIntegerPhase m (T.phase o) (T.wavelength o) z
    let slot := W.observedSlot (T.phase o) (T.wavelength o) (T.chart o) z
    G.entry a o z u v = G.partition (mixedGridCell G.labels a) ((T.chart o).symm z) *
      (carrier.re * (-registeredActualDoubleCos (slot u i) (slot v i)) -
        carrier.im * registeredActualDoubleSin (slot u i) (slot v i)) := by
  intro T m carrier slot
  rw [RegisteredGridSpectrum.oriented_entry site phase wave G a m orient o z u v hz,Complex.mul_re]
  obtain ⟨re,im⟩ := registered_actual_double_source T W W W named i o z u v
  rw [re,im]

#print axioms registered_actual_double_unique
#print axioms registered_actual_double_raw
#print axioms registered_actual_double_source
#print axioms registered_actual_double_entry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
