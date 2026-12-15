import CriticalEmbedding.Convergence.PhysicalAppendedDoubledSource

/-! Identify the fourth mean after a real U×W cubic response, without
filtering the recorded zero letters or assuming that dormant modes
have any prescribed name. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators InnerProductSpace ContDiff Topology Classical

namespace CriticalEmbedding.Convergence.FreshRegister
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "FRow" => (Key →₀ ℤ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Pos" => {s : ℝ // 0 < s}

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false


open CriticalEmbedding.Phase1

def rightCharge : FRow →+ ℤ where
  toFun m := m.sum (fun j k ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ k) j)
  map_zero' := by simp
  map_add' m k := Finsupp.sum_add_index'
    (fun j ↦ by cases j <;> rfl) (fun j a b ↦ by cases j <;> simp)

private theorem rightCharge_old (m : FRow) (h : ∀ i, m (.inr i) = 0) :
    rightCharge m = 0 := by
  change m.sum (fun j k ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ k) j) = 0
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro j _
  cases j with
  | inl => rfl
  | inr i => exact h i

private theorem rightCharge_new (A : Weight) (i : Fin A.weight.count) :
    rightCharge ((secondary A).label i) = 1 := by
  change rightCharge (Finsupp.single (Sum.inr i.val) 1) = 1
  simp [rightCharge]

private theorem split_miss (P Q : Weight) (φ : Key → X → ℝ) (wave : Key → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) (m : FRow)
    (different : ∀ a b,
      realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label φ wave) e z u a ≠ 0 →
      realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label φ wave) e z v b ≠ 0 →
      let l := rightCharge ((P.carriers φ wave).slotLabel a)
      let r := rightCharge ((Q.carriers φ wave).slotLabel b)
      rightCharge m ≠ l-r ∧ rightCharge m ≠ l+r) :
    let g := physicalGramCoefficients (P.carriers φ wave) (Q.carriers φ wave) e z u v
    g.1 m = 0 ∧ g.2 m = 0 := by
  intro g
  refine physicalGram_zero_of_no_resonance (P.carriers φ wave) (Q.carriers φ wave) e z u v m ?_
  intro a b ha hb
  have miss := different a b ha hb
  constructor
  · intro eq
    exact miss.1 ((congrArg rightCharge eq).trans (map_sub rightCharge _ _))
  · intro eq
    exact miss.2 ((congrArg rightCharge eq).trans (map_add rightCharge _ _))

private theorem primary_blank (U : Weight) (old : ∀ j, rightCharge (U.label j) = 0)
    (φ : Key → X → ℝ) (wave : Key → ℝ) (a : Option (Fin U.weight.count)) :
    rightCharge ((U.carriers φ wave).slotLabel a) = 0 := by
  cases a with
  | none => exact map_zero rightCharge
  | some j => exact old j


private theorem slot_off {W : QuarticWeight n M} (table : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (z u : X) (j : Fin W.count)
    (realOff : e.symm z ∉ tsupport (W.realField j)) (imagOff : e.symm z ∉ tsupport (W.imagField j)) :
    realVelocityCoefficients table e z u (some j) = 0 := by
  have killed (f : M → Y) (h : e.symm z ∉ tsupport f) : weightChartVelocity e f z u = 0 := by
    have germ : f =ᶠ[nhds (e.symm z)] (fun _ ↦ (0:Y)) := notMem_tsupport_iff_eventuallyEq.mp h
    have eq := germ.mfderiv_eq (I := IM) (I' := IY)
    change (mfderiv IM IY f (e.symm z)) (inverseChartTangent e z u) = 0
    rw [eq]
    simp
  have re := killed _ realOff
  have im := killed _ imagOff
  apply Prod.ext <;> ext c <;>
    simp [realVelocityCoefficients,weightFourierVelocity,weightRealSlot,weightImagSlot,demodulatedVelocity,re,im]



variable [Fintype L]

/-- The nonzero labels of a live response descend from the mixed forcing.
On the retained zero label, no assertion of nonzero charge is made. -/
theorem active_cubic_charge (site : Site) (U A C : Weight)
    (first : ∀ i j, U.label i (.inr j) = 0)
    (flat : A.weight.mean = 0)
    (uses : site.uses C (site.forcing U (secondary A) U 1))
    (i : Fin C.weight.count) (x : M) (live : x ∈ body C i) :
    C.label i = 0 ∨ |rightCharge (C.label i)| = 1 := by
  let W := secondary A
  obtain ⟨o,pos⟩ := site.atlas.part.exists_pos_of_mem (mem_univ x)
  let e := site.chart o
  have hit : x ∈ e.source := site.atlas.subordinate o (subset_tsupport (site.atlas.part o) pos.ne')
  have active : e.symm (e x) ∈ body C i := by rw [e.left_inv hit]; exact live
  rcases uses o e.target e.open_target Subset.rfl (e x) (e.map_source hit) i active with
    zero | ⟨z,_,u,v,amp⟩
  · exact Or.inl zero
  right
  by_contra bad
  have old : ∀ j, rightCharge (U.label j) = 0 := fun j => rightCharge_old _ (first j)
  let φ := site.phase o
  let w := site.wavelength o
  let k := fun T : Weight ↦ T.carriers φ w
  let g := fun P Q ↦ physicalGramCoefficients (k P) (k Q) e z u v
  have new (t : X) (j : Option (Fin W.weight.count))
      (onSlot : realVelocityCoefficients (WeightCarrierTable.integer W.weight W.label φ w)
        e z t j ≠ 0) : rightCharge ((W.carriers φ w).slotLabel j) = 1 := by
    cases j with
    | none => exact (onSlot (realVelocityCoefficients_none_of_zero_mean _ (show W.weight.mean = 0 from flat) e z t)).elim
    | some j => exact rightCharge_new A j
  have off (m : FRow) (outside : |rightCharge m| ≠ 1) :
      (g U W).1 m = 0 ∧ (g U W).2 m = 0 ∧ (g W U).1 m = 0 ∧ (g W U).2 m = 0 := by
    have miss : rightCharge m ≠ 1 ∧ rightCharge m ≠ -1 := by
      constructor <;> intro eq <;> apply outside <;> simp [eq]
    refine ⟨?_,?_,?_⟩
    · exact (split_miss U W φ w e z u v m (fun a b _ hb => by
        simpa only [primary_blank U old,new v b hb,zero_sub,zero_add] using
          And.intro miss.2 miss.1)).1
    · exact (split_miss U W φ w e z u v m (fun a b _ hb => by
        simpa only [primary_blank U old,new v b hb,zero_sub,zero_add] using
          And.intro miss.2 miss.1)).2
    · exact split_miss W U φ w e z u v m (fun a b ha _ => by
        simpa only [primary_blank U old,new u a ha,sub_zero,add_zero] using
          And.intro miss.1 miss.1)
  obtain ⟨a,b,c,d⟩ := off (C.label i) bad
  obtain ⟨a',b',c',d'⟩ := off (-(C.label i)) (by rwa [map_neg,abs_neg])
  let table := -(g U W + g W U)
  change table.1 (C.label i) + table.1 (-(C.label i)) ≠ 0 ∨
    table.2 (C.label i) - table.2 (-(C.label i)) ≠ 0 at amp
  simp [table,a,b,c,d,a',b',c',d'] at amp

#print axioms active_cubic_charge

private theorem active_separation (U C : Weight)
    (u0 : U.weight.mean = 0) (c0 : C.weight.mean = 0)
    (first : ∀ i j, U.label i (.inr j) = 0)
    (nonzero : ∀ i, U.label i ≠ 0)
    (charged : ∀ i x, x ∈ body C i → C.label i = 0 ∨ |rightCharge (C.label i)| = 1)
    (φ : Key → X → ℝ) (wave : Key → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    U.observedGram C φ wave e z u v = 0 := by
  refine (physicalGram_zero_of_no_resonance (U.carriers φ wave) (C.carriers φ wave)
    e z u v 0 ?_).1
  intro i j ui cj
  cases i with
  | none => exact (ui (realVelocityCoefficients_none_of_zero_mean _ u0 e z u)).elim
  | some i =>
    cases j with
    | none => exact (cj (realVelocityCoefficients_none_of_zero_mean _ c0 e z v)).elim
    | some j =>
      have live : e.symm z ∈ body C j := by
        by_contra outside
        exact cj (slot_off (WeightCarrierTable.integer C.weight C.label φ wave) e z v j
          (fun live => outside (Or.inl live)) (fun live => outside (Or.inr live)))
      change 0 ≠ U.label i - C.label j ∧ 0 ≠ U.label i + C.label j
      rcases charged j _ live with zero | plus
      · simpa only [zero,sub_zero,add_zero] using
          And.intro (Ne.symm (nonzero i)) (Ne.symm (nonzero i))
      have old := rightCharge_old _ (first i)
      have nz : rightCharge (C.label j) ≠ 0 := fun eq => by simp [eq] at plus
      constructor
      · intro eq
        have p := congrArg rightCharge eq
        rw [map_zero,map_sub,old,zero_sub] at p
        exact nz (neg_eq_zero.mp p.symm)
      · intro eq
        have p := congrArg rightCharge eq
        rw [map_zero,map_add,old,zero_add] at p
        exact nz p.symm

/-- Keep every original index in both sums.  Appending ignores the
second list's mean, so that no assumption on the cubic mean is needed. -/
theorem secondary_fourth_tensor_read_active (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (U V Z A C : Weight)
    (cover : MixedPrimaryCover site U) (u0 : U.weight.mean = 0) (flat : A.weight.mean = 0)
    (first : ∀ i j, U.label i (.inr j) = 0) (second : ∀ i j, V.label i (.inr j) = 0)
    (uses : site.uses C (site.forcing U (secondary A) U 1))
    (a : L) (z u v : X) (hz : z ∈ (site.chart a).target) :
    let R := site.withMaterialPhases phase wave
    let W := secondary A
    chartBilinCoefficient (R.chart a)
      (mixedFourthZeroTensor R U (V.appendModes W) (Z.appendModes C)).val u v z =
      chartBilinCoefficient (R.chart a) (mixedFourthZeroTensor R U V Z).val u v z -
        W.observedGram W (R.phase a) (R.wavelength a) (R.chart a) z u v := by
  intro R W
  rw [mixed_fourth_zero_tensor_mean site phase wave U (V.appendModes W) (Z.appendModes C) a z u v hz,
    mixed_fourth_zero_tensor_mean site phase wave U V Z a z u v hz]
  let H : Weight := ⟨{ C.weight with mean := 0, meanSmooth := contMDiff_const }, C.label⟩
  have h0 : H.weight.mean = 0 := rfl
  have w0 : W.weight.mean = 0 := flat
  have charged : ∀ i x, x ∈ body H i → H.label i = 0 ∨ |rightCharge (H.label i)| = 1 :=
    active_cubic_charge site U A C first flat uses
  have nonzero (i : Fin U.weight.count) : U.label i ≠ 0 := by
    intro zero
    have read := DFunLike.congr_fun zero (cover.primary i)
    rcases cover.label i with plus | minus
    · simpa only [plus,Finsupp.single_eq_same,Finsupp.zero_apply,one_ne_zero] using read
    · simpa [minus] using read

  let G := fun P Q : Weight => P.observedGram Q (R.phase a) (R.wavelength a) (R.chart a) z u v
  have right (A B C : Weight) (zero : C.weight.mean = 0) :
      G A (B.appendModes C) = G A B + G A C :=
    A.observedGram_append_right B C zero _ _ _ _ _ _
  have left (A B C : Weight) (zero : B.weight.mean = 0) :
      G (A.appendModes B) C = G A C + G B C :=
    A.observedGram_append_left B C zero _ _ _ _ _ _
  have cross := active_separation U H u0 h0 first nonzero charged (R.phase a) (R.wavelength a) (R.chart a) z
  have uh : G U H = 0 := cross u v
  have hu : G H U = 0 :=
    (physicalGram_zero_transpose (H.carriers (R.phase a) (R.wavelength a))
      (U.carriers (R.phase a) (R.wavelength a)) (R.chart a) z u v).trans (cross v u)
  have old : ∀ j, rightCharge (V.label j) = 0 := fun j => rightCharge_old _ (second j)
  have fresh : ∀ j, rightCharge (W.label j) ≠ 0 := fun j =>
    by rw [show rightCharge (W.label j) = 1 from rightCharge_new A j]; exact one_ne_zero
  have vw : G V W = 0 := V.observedGram_separated W w0 rightCharge old fresh _ _ _ _ _ _
  have wv : G W V = 0 := V.observedGram_separated_reverse W w0 rightCharge old fresh _ _ _ _ _ _
  change -(G U (Z.appendModes H) + G (Z.appendModes H) U +
        G (V.appendModes W) (V.appendModes W)) =
      -(G U Z + G Z U + G V V) - G W W
  rw [right U Z H h0,left Z H U h0,uh,hu,left V W (V.appendModes W) w0,
      right V V W w0,right W V W w0,vw,wv]
  ring

#print axioms secondary_fourth_tensor_read_active
end CriticalEmbedding.Convergence.FreshRegister
end
