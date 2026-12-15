import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Convergence Convergence.Smoothing
open scoped Classical BigOperators ContDiff Topology

set_option maxHeartbeats 1100000

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Old" => (ℕ ⊕ ℕ)
local notation "Word" => (Old →₀ ℤ)

/-- Pull the joint radial event back to a surviving physical word.
Only the raw keys of its actual live support are used. The input map
need not be injective on the full atlas, nor across the two clocks. -/
theorem registered_mixed_reindex
    {Key I : Type*} [DecidableEq Key] [Fintype I] [DecidableEq I]
    (m : Word)
    (read : Key → Old) (liftKey : ↥m.support → Key)
    (right : ∀ a, read (liftKey a) = a.val)
    (two : 2 ≤ m.support.card) (mass : (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4)
    (zone : Key → Finset Key) (nearby : ∀ a b, liftKey b ∈ zone (liftKey a))
    (pencil : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) → StrongDual ℝ X → Matrix I I ℝ)
    (carrier : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) → Key → StrongDual ℝ X)
    (fast : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) → ℝ) (wave : Key → ℝ) (mixed : ℝ)
    (joint : ∀ w : Key →₀ ℤ, 2 ≤ w.support.card → (∑ k ∈ w.support, |(w k:ℝ)|) ≤ 4 →
      (∀ a ∈ w.support, ∀ b ∈ w.support, b ∈ zone a) →
      ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key, (∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1)) = w ∧
        let e : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) := (some s,l)
        mixed < |(pencil e
          (∑ k ∈ w.support, ((w k:ℝ)*(fast e/wave k)) • carrier e k)).det|) :
    ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key,
      let e : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) := (some s,l)
      let w := (∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1))
      (∀ a : ↥m.support, w (liftKey a) = m a.val) ∧
      (∀ k ∈ w.support, ∃ a : ↥m.support, liftKey a = k) ∧
      ∀ (ξ : Old → StrongDual ℝ X) (givenWave : Old → ℝ),
        (∀ a : ↥m.support, ξ a.val = carrier e (liftKey a)) →
        (∀ a : ↥m.support, givenWave a.val = wave (liftKey a)) →
        mixed < |(pencil e
          (∑ a ∈ m.support, ((m a:ℝ)*(fast e/givenWave a)) • ξ a)).det| := by
  classical
  have inj : Injective liftKey := by
    intro a b h
    exact Subtype.ext ((right a).symm.trans ((congrArg read h).trans (right b)))
  let L := Finset.univ.image liftKey
  let w : Key →₀ ℤ :=
    { support := L
      toFun := fun k => if k ∈ L then m (read k) else 0
      mem_support_toFun := by
        intro k
        change k ∈ L ↔ (if k ∈ L then m (read k) else 0) ≠ 0
        by_cases h : k ∈ L
        · rw [if_pos h]
          obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
          rw [right]
          exact iff_of_true h (Finsupp.mem_support_iff.mp a.property)
        · simp [h] }
  have head (a : ↥m.support) : w (liftKey a) = m a.val := by
    have member : liftKey a ∈ L := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    change (if liftKey a ∈ L then m (read (liftKey a)) else 0) = _
    rw [if_pos member,right]
  have outside (k) (hk : k ∈ w.support) : ∃ a, liftKey a = k := by
    have mem : k ∈ Finset.univ.image liftKey := hk
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp mem
    exact ⟨a,ha⟩
  have size : 2 ≤ w.support.card := by
    change 2 ≤ (Finset.univ.image liftKey).card
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
    exact two
  have sum : (∑ k ∈ w.support, |(w k:ℝ)|) ≤ 4 := by
    change (∑ k ∈ Finset.univ.image liftKey, |(w k:ℝ)|) ≤ 4
    rw [Finset.sum_image inj.injOn]
    simp only [head]
    refine le_of_eq_of_le ?_ mass
    exact Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ a.property)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩) (fun _ _ ↦ rfl)
  have same (a) (ha : a ∈ w.support) (b) (hb : b ∈ w.support) : b ∈ zone a := by
    obtain ⟨u,rfl⟩ := outside a ha
    obtain ⟨v,rfl⟩ := outside b hb
    exact nearby u v
  obtain ⟨s,l,equal,ok⟩ := joint w size sum same
  refine ⟨s,l,?_⟩
  intro e raw
  have eq : raw = w := equal
  refine ⟨fun a => by rw [eq]; exact head a,fun k hk => outside k (by rwa [← eq]),?_⟩
  intro ξ givenWave actual width
  have matchSum :
      (∑ k ∈ w.support, ((w k:ℝ)*(fast e/wave k)) • carrier e k) =
        ∑ a ∈ m.support, ((m a:ℝ)*(fast e/givenWave a)) • ξ a := by
    change (∑ k ∈ Finset.univ.image liftKey, ((w k:ℝ)*(fast e/wave k)) • carrier e k) = _
    rw [Finset.sum_image inj.injOn]
    simp only [head,← actual,← width]
    exact Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ a.property)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩) (fun _ _ ↦ rfl)
  rw [← matchSum]
  exact ok

variable {M L : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "Site" => MixedPhysicalSite Old L n M
local notation "Weight" => MixedPhysicalWeight Old n M

/-- The geometry of an old slot is tested from a *single common point*.
The primary gain, quadratic solve and cubic solve may each enlarge its
closed support once. The first enlargement has its own indexing type. -/
theorem registered_mixed_selected {Cut Cut₀ Node I : Type*}
    [DecidableEq Node] [Fintype I] [DecidableEq I]
    (site : Site) (U V Z W : Weight) (i : Fin 3)
    (first : U.hasLetterOrder 1) (second : 1 ≤ i.val → V.hasLetterOrder 2)
    (third : 2 ≤ i.val → Z.hasLetterOrder 3)
    (room₀ window₀ : Cut₀ → Set M) (room w₂ w₃ : Cut → Set M)
    (letters : ∀ B : Set M, U.occupiedLetters B ⊆ W.occupiedLetters (returnSourceRegion room₀ window₀ B))
    (placed₂ : 1 ≤ i.val → V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (placed₃ : 2 ≤ i.val → Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (oldName : ∀ a : Fin W.weight.count, W.label a = Finsupp.single (.inl a.val : Old) 1)
    (b : L) (alphabet : Finset Old) (body : Set X) (m : Word)
    (selected : m ∈ selectedReturnWordSet alphabet (i.val+2) body (site.forcing U V Z i b))
    (two : 2 ≤ m.support.card) (number : Node ≃ Fin W.weight.count) :
    let Key := Σ _t : Fin 2, Node
    let raw := fun s : Fin W.weight.count ↦ (⟨0,number.symm s⟩ : Key)
    let region := fun z : X ↦ returnSourceRegion room₀ window₀ (returnSourceRegion room w₂
      (returnSourceRegion room w₃ {(site.chart b).symm z}))
    ∀ (zone : Key → Finset Key),
    (∀ z ∈ body, ∀ a ∈ W.occupiedModes (region z), ∀ d ∈ W.occupiedModes (region z),
      raw d ∈ zone (raw a)) →
    ∀ (pencil : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) → StrongDual ℝ X → Matrix I I ℝ)
      (carrier : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) → Key → StrongDual ℝ X)
      (fast : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) → ℝ) (wave : Key → ℝ) (mixed : ℝ),
    (∀ w : Key →₀ ℤ, 2 ≤ w.support.card → (∑ k ∈ w.support, |(w k:ℝ)|) ≤ 4 →
      (∀ a ∈ w.support, ∀ d ∈ w.support, d ∈ zone a) →
      ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key, (∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1)) = w ∧
        let e : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) := (some s,l)
        mixed < |(pencil e
          (∑ k ∈ w.support, ((w k:ℝ)*(fast e/wave k)) • carrier e k)).det|) →
    ∃ z ∈ body, ∃ slot : ↥m.support → Fin W.weight.count,
      (∀ a, (.inl (slot a).val : Old) = a.val ∧ slot a ∈ W.occupiedModes (region z)) ∧
      ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key,
        let e : (Option (Fin 4 → Fin 3) × (Fin 4 → Key)) := (some s,l)
        let w := (∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1))
        (∀ a : ↥m.support, w (raw (slot a)) = m a.val) ∧
        (∀ k ∈ w.support, ∃ a : ↥m.support, raw (slot a) = k) ∧
        ∀ (ξ : Old → StrongDual ℝ X) (givenWave : Old → ℝ),
          (∀ a : ↥m.support, ξ a.val = carrier e (raw (slot a))) →
          (∀ a : ↥m.support, givenWave a.val = wave (raw (slot a))) →
          mixed < |(pencil e
            (∑ a ∈ m.support, ((m a:ℝ)*(fast e/givenWave a)) • ξ a)).det| := by
  classical
  intro Key raw region zone together pencil carrier fast wave mixed joint
  obtain ⟨_,_,mass,z,hz,u,v,active⟩ := selectedReturnWordSet_spec selected
  let B : Set M := {(site.chart b).symm z}
  let C := returnSourceRegion room w₃ B
  have incl : B ⊆ C := Set.subset_union_left
  have support : m.support ⊆ occupiedFeedbackPalette U V Z i B := by
    have spec := occupied_integer_feedback site U V Z i first second third B b z u v
      (Set.mem_singleton _)
    have word : m ∈ integerPrimaryWords (occupiedFeedbackPalette U V Z i B) (i.val+2) := by
      by_contra absent
      have opposite : -m ∉ integerPrimaryWords (occupiedFeedbackPalette U V Z i B) (i.val+2) :=
        fun yes ↦ absent (by simpa using integerPrimaryWords_neg yes)
      obtain ⟨p₁,q₁⟩ := spec _ absent
      obtain ⟨p₂,q₂⟩ := spec _ opposite
      have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
      simp [p₁,p₂,q₁,q₂] at present
    exact (integerPrimaryWords_support_mass word).1
  have inc : occupiedFeedbackPalette U V Z i B ⊆
      U.occupiedLetters (returnSourceRegion room w₂ C) := by
    intro l hl
    by_cases hi : 2 ≤ i.val
    · exact occupiedFeedbackPalette_pullback U V Z room w₂ w₃
        (placed₂ (by omega)) (placed₃ hi) B i hl
    unfold occupiedFeedbackPalette at hl
    rw [if_neg hi,Finset.union_empty] at hl
    by_cases hj : 1 ≤ i.val
    · rw [if_pos hj] at hl
      apply occupiedThirdPalette_pullback U V room w₂ (placed₂ hj) C
      exact Finset.union_subset_union (U.occupiedLetters_mono incl) (V.occupiedLetters_mono incl) hl
    · rw [if_neg hj,Finset.union_empty] at hl
      exact U.occupiedLetters_mono (fun _ hx ↦ Or.inl (incl hx)) hl
  have lift (a : ↥m.support) : ∃ k : Fin W.weight.count,
      (.inl k.val : Old) = a.val ∧ k ∈ W.occupiedModes (region z) := by
    have ha : a.val ∈ W.occupiedLetters (region z) :=
      letters _ (inc (support a.property))
    obtain ⟨k,hk,hit⟩ := Finset.mem_biUnion.mp ha
    refine ⟨k,?_,hk⟩
    by_contra notLabel
    rw [oldName] at hit
    exact (Finsupp.mem_support_iff.mp hit) (Finsupp.single_eq_of_ne (Ne.symm notLabel))
  choose slot used using lift
  refine ⟨z,hz,slot,used,?_⟩
  let read := fun k : Key ↦ (.inl (number k.2).val : Old)
  have right (a : ↥m.support) : read (raw (slot a)) = a.val := by
    simp only [read,raw,Equiv.apply_symm_apply]
    exact (used a).1
  exact registered_mixed_reindex (n:=n) (I:=I) m read (fun a ↦ raw (slot a)) right two
    (mass.trans (by exact_mod_cast (show i.val+2 ≤ 4 by omega))) zone
    (fun a d ↦ together z hz _ (used a).2 _ (used d).2) pencil carrier fast wave mixed joint

#print axioms registered_mixed_reindex
#print axioms registered_mixed_selected

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
