import CriticalEmbedding.Incidence.SharpBaselineWitness
import CriticalEmbedding.Incidence.GoodCopyDerivative
import CriticalEmbedding.Incidence.SiteCost
import CriticalEmbedding.Coefficients.PurePointSites

/-!
# Protected copies from the actual baseline relation

The funded names keep their bank, duplicate and copy identifiers. An
enabled bank with nonzero measured coefficients has a rank-one principal
on one private group. This excludes simultaneous weak marks for its two
copies, even when the marks come from different sites using different local
representatives of the null line. Closed site supports inherit the same
exclusion and provide the two open regions for a common copy partition.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.ActualCopies

open Set Function Matrix MasterGroup BaselineBlocks FundedBaseline OldRows OldClassification
  SharpBaseline CriticalEmbedding.Coefficients
open scoped Classical BigOperators Topology Manifold ContDiff

variable {Q T N O L A I : Type*} {n m q : ℕ}

/-- A private group identifier keeps quintuple and triple names disjoint. -/
def privateGroup : PaidName Q T → Q ⊕ T
  | .inl (q,_) => .inl q
  | .inr (j,_) => .inr j

def OnePaidGroup (f : PaidName Q T → ℝ) : Prop :=
  ∀ i j, f i ≠ 0 → f j ≠ 0 → privateGroup i = privateGroup j

private theorem one_of_quint (f : PaidName Q T → ℝ) (k : Q)
    (hw : ∀ j, j ≠ k → (fun r : Fin 5 => f (.inl (j,r))) = 0)
    (ht : (fun j (r : Fin 3) => f (.inr (j,r))) = 0) : OnePaidGroup f := by
  have one (p : PaidName Q T) (hp : f p ≠ 0) : privateGroup p = .inl k := by
    rcases p with ⟨j,s⟩ | ⟨j,s⟩
    · have hj : j = k := by by_contra h; exact hp (congrFun (hw j h) s)
      exact congrArg Sum.inl hj
    · exact (hp (congrFun (congrFun ht j) s)).elim
  intro i j hi hj
  exact (one i hi).trans (one j hj).symm

private theorem one_of_triple (f : PaidName Q T → ℝ) (k : T)
    (hw : (fun j (r : Fin 5) => f (.inl (j,r))) = 0)
    (ht : ∀ j, j ≠ k → (fun r : Fin 3 => f (.inr (j,r))) = 0) : OnePaidGroup f := by
  have one (p : PaidName Q T) (hp : f p ≠ 0) : privateGroup p = .inr k := by
    rcases p with ⟨j,s⟩ | ⟨j,s⟩
    · exact (hp (congrFun (congrFun hw j) s)).elim
    · have hj : j = k := by by_contra h; exact hp (congrFun (ht j h) s)
      exact congrArg Sum.inr hj
  intro i j hi hj
  exact (one i hi).trans (one j hj).symm

section Register

variable {G : Type*} [Fintype G] [Fintype Q] [Fintype T]

/-- Zero and rank-one principals are both allowed. In the zero case
private-to-all entries recover every zero coefficient separately. -/
theorem one_group_of_principal (layout : Layout G Q T) (f : PaidName Q T → ℝ)
    (H : Matrix (Vertices G Q T) (Vertices G Q T) ℝ)
    (he : H = register layout (fun j r => f (.inl (j,r))) (fun j r => f (.inr (j,r))) 0 0 0)
    (hH : H = 0 ∨ ∃ (z : Vertices G Q T → ℝ) (c : ℝ), z ≠ 0 ∧ c ≠ 0 ∧ H = c • Funded.covectorSquare z) :
    OnePaidGroup f := by
  rcases hH with hz | ⟨z,c,hn,hc,hz⟩
  · have hreg := he.symm.trans hz
    obtain ⟨h₁,h₂⟩ := private_entries_injective layout (fun j r => f (.inl (j,r))) (fun j r => f (.inr (j,r))) 0 0 0
      (fun i j => congrFun (congrFun hreg (.inl i)) j)
    rintro (⟨i,s⟩ | ⟨i,s⟩) j hi
    · exact (hi (congrFun (congrFun h₁ i) s)).elim
    · exact (hi (congrFun (congrFun h₂ i) s)).elim
  · rcases rank_one_single_group layout _ _ z c hc hn (he.symm.trans hz) with ⟨i,hi,ht⟩ | ⟨j,hw,hj⟩
    · exact one_of_quint f i hi ht
    · exact one_of_triple f j hw hj

end Register

section Physical

variable {inc : L → A → Prop} [Fintype L] [Fintype A] [Fintype I] [Fintype (Edge inc)]
  [Fintype Q] [Fintype T]

/-- Genuine single paid group at each enabled type and at each material
baseline dependence. Disabled paid names belong to the old fallback
rows, so no fictitious bank condition is imposed on them. -/
theorem actual_one_paid_group (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ k, c k ≠ 0) (name : Fin q ≃ FullName (Name inc I) Q T)
    (P : Matrix (Fin n) (FullVertex (OldVertices L A I Q T) (Fin (m+12)) Q T) ℝ)
    (t : Fin q → ℝ) (ht : t ≠ 0) :
    let B := fundedSquares layout enabled c name
    let D := combination B t
    combination (actualRows P B) t = 0 → D.rank ≤ 2 →
    Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet D)) ≤ 1 →
    (∀ a, enabled a → LinearIndependent ℝ (fun j : ↥(columnSet D ∩ {i | tag i = some a} : Set _) => P.col j.val)) →
    ∀ a, enabled a → OnePaidGroup (fun i => t (name.symm (.inr (a,i)))) := by
  intro B D hrel hr hk hbank
  have hfaith := fullTable_faithful layout enabled c hc name
  have hne : D ≠ 0 := fun h => ht (hfaith (h.trans (map_zero (combinationLinearMap B)).symm))
  have hs : D.IsSymm := by
    ext i j
    change combination B t j i = combination B t i j
    simp only [combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    change t k * (_ * _) = t k * (_ * _)
    ring
  have hcongr : P * D * P.transpose = 0 := by
    change P * (∑ i, t i • B i) * P.transpose = 0
    simpa only [actualRows,evaluate,combination,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using hrel
  obtain ⟨u,w,he,_,hw,hPu,_⟩ := Funded.exists_short_factor_of_null P D (columnSet D) hs hr hne hcongr
    (fun j hj i => zero_off_columnSet D hj i) hk
  have hcomp := funded_compatible layout enabled c hc name t
  intro a ha
  let slots (p : PaidName Q T) : ℝ := t (name.symm (.inr (a,p)))
  have principal : bankBlock a D=register (layout a) (fun j r => slots (.inl (j,r)))
      (fun j r => slots (.inr (j,r))) 0 0 0 := by
    change bankBlock a (combination (fun i => Funded.covectorSquare (tableFirst layout enabled
      (old (I := I) (Q := Q) (T := T) c) (fallback (I := I) (Q := Q) (T := T) c) (name i))) t)=_
    exact bank_principal (O := OldVertices L A I Q T) layout enabled
      (old (I := I) (Q := Q) (T := T) c) (fallback (I := I) (Q := Q) (T := T) c) name t a ha
  apply one_group_of_principal (layout a) slots (bankBlock a D) principal
  by_cases hzero : (fun j => u (.inr (a,j))) = 0
  · left
    ext i j
    rw [he]
    change (u (.inr (a,i))*w (.inr (a,j))+w (.inr (a,i))*u (.inr (a,j)))/2 = 0
    rw [show u (.inr (a,i)) = 0 from congrFun hzero i,show u (.inr (a,j)) = 0 from congrFun hzero j]
    ring
  · obtain ⟨_,b,hb,hprincipal⟩ := occupied_bank_square D P enabled u w he hcomp.diagonal hcomp.disabled hw hPu
      (fun a ha => supported_kernel_bot_of_independent_columns P _ (hbank a ha)) a hzero
    exact Or.inr ⟨_,b,hzero,hb,hprincipal⟩

end Physical

/-- Every physical private group now carries the copy number of its
duplicate. A second index records the receiving bank of a group as a whole. -/
abbrev DuplicateGroup (Q T : Type*) := Fin 2 × (Q ⊕ T)
abbrev DuplicatePaid (Q T : Type*) := PaidName (Q × Fin 2) (T × Fin 2)
abbrev DuplicateName (N Q T : Type*) := FullName N (Q × Fin 2) (T × Fin 2)

/-- Source bank, group and copy of the one paid coordinate, for a
quintuple or a triple slot. Old or isolated held names have no copy. -/
def copyOf : DuplicateName N Q T → Option (DuplicateGroup Q T × Fin 2)
  | .inl _ => none
  | .inr (a,.inl ((i,b),_)) => some ((a,.inl i),b)
  | .inr (a,.inr ((j,b),_)) => some ((a,.inr j),b)

/-- Decode a nonzero weak target at a named source bank. -/
theorem paid_of_copy {g : DuplicateGroup Q T} {b : Fin 2} (i : DuplicateName N Q T)
    (h : copyOf i = some (g,b)) :
    ∃ p : DuplicatePaid Q T, i = .inr (g.1,p) ∧
      privateGroup p = (Sum.map (fun k => (k,b)) (fun j => (j,b)) g.2) := by
  rcases g with ⟨a,k⟩
  rcases i with n | ⟨a',p⟩
  · simp [copyOf] at h
  · rcases p with ⟨⟨i,b'⟩,s⟩ | ⟨⟨j,b'⟩,s⟩
    · change some ((a',Sum.inl i),b') = some ((a,k),b) at h
      obtain ⟨ha,hk,hb⟩ := (show a' = a ∧ (Sum.inl i : Q ⊕ T) = k ∧ b' = b by
        simpa [Prod.ext_iff,and_assoc] using h)
      subst a'; subst k; subst b'
      exact ⟨_,rfl,rfl⟩
    · change some ((a',Sum.inr j),b') = some ((a,k),b) at h
      obtain ⟨ha,hk,hb⟩ := (show a' = a ∧ (Sum.inr j : Q ⊕ T) = k ∧ b' = b by
        simpa [Prod.ext_iff,and_assoc] using h)
      subst a'; subst k; subst b'
      exact ⟨_,rfl,rfl⟩

/-- For any one baseline relation, an enabled bank cannot contribute
live measured slots of two different copies of the same group. -/
theorem distinct_copy_exclusion (name : Fin q ≃ DuplicateName N Q T) (w : Fin q → ℝ)
    (g : DuplicateGroup Q T) (h : OnePaidGroup (fun p => w (name.symm (.inr (g.1,p)))))
    (i₀ i₁ : Fin q) (h₀ : copyOf (name i₀) = some (g,0)) (h₁ : copyOf (name i₁) = some (g,1))
    (hw₀ : w i₀ ≠ 0) (hw₁ : w i₁ ≠ 0) : False := by
  obtain ⟨p,hp,pg⟩ := paid_of_copy (name i₀) h₀
  obtain ⟨s,hs,sg⟩ := paid_of_copy (name i₁) h₁
  have ap : name.symm (.inr (g.1,p)) = i₀ := by rw [← hp,name.symm_apply_apply]
  have as' : name.symm (.inr (g.1,s)) = i₁ := by rw [← hs,name.symm_apply_apply]
  have e := h p s (by simpa [ap] using hw₀) (by simpa [as'] using hw₁)
  rw [pg,sg] at e
  rcases g with ⟨a,k | j⟩ <;> simp at e

section Cores

variable {M S : Type*}

/-- The unions refer to the finite site labels, including repeated uses
of the same target. They use identical supports for both sides of M2. -/
def typeSites (K : S → Set M) (target : S → Fin q) (receiver : Fin q → Fin 2) (a : Fin 2) : Set M :=
  {x | ∃ s, x ∈ K s ∧ receiver (target s) = a}

def weakSites (K : S → Set M) (target : S → Fin q) (name : Fin q ≃ DuplicateName N Q T)
    (g : DuplicateGroup Q T) (b : Fin 2) : Set M :=
  {x | ∃ s, x ∈ K s ∧ copyOf (name (target s)) = some (g,b)}

/-- Two local marked representatives on intersecting cores are compared
on the actual relation line. Uniform positive core lower bounds imply
the nonvanishing used here without an orientation choice. -/
theorem protected_core_unions (name : Fin q ≃ DuplicateName N Q T) (rows : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (enabled : M → Fin 2 → Prop) (K : S → Set M) (target : S → Fin q) (receiver : Fin q → Fin 2)
    (hen : ∀ s x, x ∈ K s → enabled x (receiver (target s)))
    (hel : ∀ s x, x ∈ K s → ∃ w, combination (rows x) w = 0 ∧ w (target s) ≠ 0)
    (hcor : ∀ x, BaselineCorankAtMostOne (rows x))
    (hgrp : ∀ x w, w ≠ 0 → combination (rows x) w = 0 → ∀ a, enabled x a →
      OnePaidGroup (fun p => w (name.symm (.inr (a,p))))) :
    ProtectedCopies (typeSites K target receiver) Prod.fst (weakSites K target name) := by
  intro g
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨⟨s,hx,hs⟩,⟨s₀,hx₀,h₀⟩⟩,⟨s₁,hx₁,h₁⟩⟩
  obtain ⟨w,hw,hwi⟩ := hel s₀ x hx₀
  obtain ⟨v,hv,hvi⟩ := hel s₁ x hx₁
  have hn : w ≠ 0 := fun eq => hwi (congrFun eq _)
  obtain ⟨scale,he⟩ := baselineRelations_proportional (hcor x) hn hw hv
  have hw' : w (target s₁) ≠ 0 := by
    intro hz
    exact hvi (by rw [he]; simp [hz])
  have ha : enabled x g.1 := hs ▸ hen s x hx
  exact distinct_copy_exclusion name w g (hgrp x w hn hw _ ha) (target s₀) (target s₁) h₀ h₁ hwi hw'

/-- All three supports involved in a forbidden intersection lift to a
single old core point. The copy exclusion survives on the closed supports
and hence on every smooth site transition. -/
theorem protected_tsupport [Fintype S] [TopologicalSpace M] (name : Fin q ≃ DuplicateName N Q T)
    (K : S → Set M) (χ : S → M → ℝ) (target : S → Fin q) (receiver : Fin q → Fin 2)
    (hinc : ∀ f : Finset S, (⋂ s ∈ f, K s) = ∅ → (⋂ s ∈ f, tsupport (χ s)) = ∅)
    (h : ProtectedCopies (typeSites K target receiver) Prod.fst (weakSites K target name)) :
    ProtectedCopies (typeSites (fun s => tsupport (χ s)) target receiver) Prod.fst
      (weakSites (fun s => tsupport (χ s)) target name) := by
  intro g
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨⟨s,hs,hn⟩,⟨s₀,hs₀,hn₀⟩⟩,⟨s₁,hs₁,hn₁⟩⟩
  obtain ⟨y,hy⟩ := active_sites_have_common_core K χ hinc x
  have hl (i : S) (hi : x ∈ tsupport (χ i)) : y ∈ K i :=
    (Finset.mem_filter.mp (hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))).2
  exact Set.eq_empty_iff_forall_notMem.mp (h g) y ⟨⟨⟨s,hl s hs,hn⟩,⟨s₀,hl s₀ hs₀,hn₀⟩⟩,⟨s₁,hl s₁ hs₁,hn₁⟩⟩

end Cores

section ActualCores

variable {M S : Type*} {inc : L → A → Prop} [Fintype L] [Fintype A] [Fintype I] [Fintype (Edge inc)]
  [Fintype Q] [Fintype T]

abbrev CopyVertex (L A I Q T : Type*) (m : ℕ) :=
  FullVertex (OldVertices L A I (Q × Fin 2) (T × Fin 2)) (Fin (m+12)) (Q × Fin 2) (T × Fin 2)

def formalAt (layout : M → Fin 2 → Layout (Fin (m+12)) (Q × Fin 2) (T × Fin 2))
    (enabled : M → Fin 2 → Prop) (c : M → Edge inc → ℝ) (name : Fin q ≃ DuplicateName (Name inc I) Q T)
    (x : M) := fundedSquares (layout x) (enabled x) (c x) name

/-- M2 on the genuine core families. The same pair-kernel, sparse rank,
enabled-register and old flag tests used to construct the baseline null
line also prove its copy exclusion; all row matrices share the material P. -/
theorem actual_protected_cores (layout : M → Fin 2 → Layout (Fin (m+12)) (Q × Fin 2) (T × Fin 2))
    (enabled : M → Fin 2 → Prop) (c : M → Edge inc → ℝ) (hc : ∀ x k, c x k ≠ 0)
    (hgraph : ∀ {l j : L} {a b : A}, l ≠ j → a ≠ b → inc l a → inc l b → inc j a → inc j b → False)
    (name : Fin q ≃ DuplicateName (Name inc I) Q T) (P : M → Matrix (Fin n) (CopyVertex L A I Q T m) ℝ)
    (K : S → Set M) (target : S → Fin q) (receiver : Fin q → Fin 2) :
    let B := formalAt layout enabled c name
    let rows := fun x => actualRows (P x) (B x)
    let cols := fun x t => columnSet (combination (B x) t)
    (∀ s x, x ∈ K s → enabled x (receiver (target s))) →
    (∀ s x, x ∈ K s → ∃ w, combination (rows x) w = 0 ∧ w (target s) ≠ 0) →
    (∀ x t, combination (rows x) t = 0 → (combination (B x) t).rank ≤ 2) →
    (∀ x t u, combination (rows x) t = 0 → combination (rows x) u = 0 → t ≠ 0 → u ≠ 0 →
      Module.finrank ℝ (Funded.supportedFirstKernel (P x) (cols x t ∪ cols x u)) ≤ 1) →
    (∀ x w, Flag (inverseShifts (O := OldIsolates I (Q × Fin 2) (T × Fin 2)) (c x)) w →
      ((P x).submatrix id Sum.inl).mulVec w ≠ 0) →
    (∀ x t, combination (rows x) t = 0 → t ≠ 0 → ∀ a, enabled x a →
      LinearIndependent ℝ (fun j : ↥(cols x t ∩ {i | tag i = some a} : Set _) => (P x).col j.val)) →
    ProtectedCopies (typeSites K target receiver) Prod.fst (weakSites K target name) := by
  intro B rows cols hen hel hr hu hf hb
  apply protected_core_unions name rows enabled K target receiver hen hel
  · intro x
    exact funded_baseline_corank (layout x) (enabled x) (c x) (hc x) hgraph name (P x)
      (hr x) (hu x) (hf x) (hb x)
  · intro x w hn hrel
    have hker := hu x w w hrel hrel hn hn
    rw [Set.union_self] at hker
    exact actual_one_paid_group (layout x) (enabled x) (c x) (hc x) name (P x) w hn hrel (hr x w hrel) hker (hb x w hrel hn)

end ActualCores

section CommonPartition

variable {M S E H F : Type*} [Fintype S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem selectedSites_closed (K : S → Set M) (p : S → Prop) (hK : ∀ s, IsClosed (K s)) :
    IsClosed {x | ∃ s, x ∈ K s ∧ p s} := by
  have he : {x | ∃ s, x ∈ K s ∧ p s} = ⋃ s : {i : S // p i}, K s.val := by
    ext x
    constructor
    · rintro ⟨s,hx,hs⟩
      exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,hx⟩
    · intro hx
      obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
      exact ⟨s.val,hs,s.property⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun i => hK i.val

/-- A good copy is an open set disjoint from every closed support
requiring that copy's funding names to be weak. -/
def goodCopy (K : S → Set M) (target : S → Fin q) (name : Fin q ≃ DuplicateName N Q T)
    (g : DuplicateGroup Q T) (b : Fin 2) : Set M := (weakSites K target name g b)ᶜ

theorem goodCopy_open (K : S → Set M) (hK : ∀ s, IsClosed (K s)) (target : S → Fin q)
    (name : Fin q ≃ DuplicateName N Q T) (g : DuplicateGroup Q T) (b : Fin 2) :
    IsOpen (goodCopy K target name g b) :=
  (selectedSites_closed K (fun s => copyOf (name (target s)) = some (g,b)) hK).isOpen_compl

theorem goodCopies_cover (K : S → Set M) (target : S → Fin q) (name : Fin q ≃ DuplicateName N Q T)
    (receiver : Fin q → Fin 2)
    (hp : ProtectedCopies (typeSites K target receiver) Prod.fst (weakSites K target name)) (g : DuplicateGroup Q T) :
    typeSites K target receiver g.1 ⊆ ⋃ b : Fin 2, goodCopy K target name g b := by
  intro x hx
  by_cases h₀ : x ∈ weakSites K target name g 0
  · refine Set.mem_iUnion.mpr ⟨1,?_⟩
    intro h₁
    exact Set.eq_empty_iff_forall_notMem.mp (hp g) x ⟨⟨hx,h₀⟩,h₁⟩
  · exact Set.mem_iUnion.mpr ⟨0,h₀⟩

/-- The partition is selected for every duplicate group before its slow
coefficient is supplied. It keeps the full strength on each assigned
piece and annihilates the derivative of that strength at all points. -/
theorem exists_protected_partitions (K : S → Set M) (hK : ∀ s, IsClosed (K s)) (target : S → Fin q)
    (name : Fin q ≃ DuplicateName N Q T) (receiver : Fin q → Fin 2)
    (hp : ProtectedCopies (typeSites K target receiver) Prod.fst (weakSites K target name)) :
    ∃ θ : (g : DuplicateGroup Q T) → SmoothPartitionOfUnity (Fin 2) J M (typeSites K target receiver g.1),
      ∀ g, (θ g).IsSubordinate (goodCopy K target name g) ∧
        ∀ f : M → F, ContMDiff J 𝓘(ℝ,F) ∞ f → support f ⊆ typeSites K target receiver g.1 →
          (∀ b, ContMDiff J 𝓘(ℝ,F) ∞ (fun x => θ g b x • f x) ∧
            tsupport (fun x => θ g b x • f x) ⊆ goodCopy K target name g b) ∧
          (∀ x, ∑ b, θ g b x • f x = f x) ∧
          ∀ (strength : Fin 2 → M → ℝ) (C : ℝ),
            (∀ b x, x ∈ goodCopy K target name g b → strength b x = C) →
            (∀ x, ∑ b, strength b x • (θ g b x • f x) = C • f x) ∧
            ∀ b x, (mvfderiv J (strength b) x).smulRight (θ g b x • f x) = 0 := by
  have hall (g : DuplicateGroup Q T) := exists_common_smooth_copy_partition (I := J) (F := F)
    (selectedSites_closed K (fun s => receiver (target s) = g.1) hK)
    (goodCopy K target name g) (goodCopy_open K hK target name g) (goodCopies_cover K target name receiver hp g)
  choose θ hs hf using hall
  refine ⟨θ,fun g => ⟨hs g,?_⟩⟩
  intro f hsm hsup
  obtain ⟨hpiece,hsum⟩ := hf g f hsm hsup
  refine ⟨hpiece,hsum,?_⟩
  intro strength C hplateau
  exact ⟨sum_copy_strength_eq (θ g) (hs g) f hsup strength C hplateau,
    copy_strength_differential_term_eq_zero (θ g) (hs g) f strength C
      (goodCopy_open K hK target name g) hplateau⟩

/-- Use the same common thickening as the site-amplitude election. The
partition avoids the entire closed weak target supports. -/
theorem common_partitions_on_sites (K : S → Set M) (χ : S → M → ℝ) (target : S → Fin q)
    (name : Fin q ≃ DuplicateName N Q T) (receiver : Fin q → Fin 2)
    (hinc : ∀ f : Finset S, (⋂ s ∈ f, K s) = ∅ → (⋂ s ∈ f, tsupport (χ s)) = ∅)
    (h : ProtectedCopies (typeSites K target receiver) Prod.fst (weakSites K target name)) :
    let W := fun s => tsupport (χ s)
    ∃ θ : (g : DuplicateGroup Q T) → SmoothPartitionOfUnity (Fin 2) J M (typeSites W target receiver g.1),
      ∀ g, (θ g).IsSubordinate (goodCopy W target name g) ∧
        ∀ f : M → F, ContMDiff J 𝓘(ℝ,F) ∞ f → support f ⊆ typeSites W target receiver g.1 →
          (∀ b, ContMDiff J 𝓘(ℝ,F) ∞ (fun x => θ g b x • f x) ∧
            tsupport (fun x => θ g b x • f x) ⊆ goodCopy W target name g b) ∧
          (∀ x, ∑ b, θ g b x • f x = f x) ∧
          ∀ (strength : Fin 2 → M → ℝ) (C : ℝ),
            (∀ b x, x ∈ goodCopy W target name g b → strength b x = C) →
            (∀ x, ∑ b, strength b x • (θ g b x • f x) = C • f x) ∧
            ∀ b x, (mvfderiv J (strength b) x).smulRight (θ g b x • f x) = 0 := by
  intro W
  exact exists_protected_partitions W (fun _ => isClosed_tsupport _) target name receiver
    (protected_tsupport name K χ target receiver hinc h)

/-- The donor in position i changes from full strength C to unit strength
at its marked plateaus. Each switch keeps its own original target name. -/
def donorStrength (χ : S → M → ℝ) (target : S → Fin q) (C : ℝ) (i : Fin q) (x : M) : ℝ :=
  1 + (C-1) * ∏ s ∈ (Finset.univ.filter fun s => target s = i), (1 - χ s x)

theorem donorStrength_smooth (χ : S → M → ℝ) (hχ : ∀ s, ContMDiff J 𝓘(ℝ,ℝ) ∞ (χ s))
    (target : S → Fin q) (C : ℝ) (i : Fin q) :
    ContMDiff J 𝓘(ℝ,ℝ) ∞ (donorStrength χ target C i) := by
  have hp (z : Finset S) : ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun x => ∏ s ∈ z, (1 - χ s x)) := by
    induction z using Finset.induction_on with
    | empty => simpa using (contMDiff_const : ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun _ : M => (1 : ℝ)))
    | @insert s z hs ih => simpa only [Finset.prod_insert hs,Pi.mul_def] using (contMDiff_const.sub (hχ s)).mul ih
  exact contMDiff_const.add (contMDiff_const.mul (hp _))

theorem donorStrength_on_mark (χ : S → M → ℝ) (target : S → Fin q) (C : ℝ) (s : S) (x : M)
    (hs : χ s x = 1) : donorStrength χ target C (target s) x = 1 := by
  unfold donorStrength
  let donors := Finset.univ.filter (fun t : S => target t = target s)
  have hs' : s∈donors := Finset.mem_filter.mpr ⟨Finset.mem_univ s,rfl⟩
  have hz : (∏ t ∈ donors, (1-χ t x))=0 := Finset.prod_eq_zero hs' (by rw [hs,sub_self])
  change 1+(C-1)*(∏ t ∈ donors, (1-χ t x))=1
  rw [hz,mul_zero,add_zero]

theorem donorStrength_on_good (χ : S → M → ℝ) (target : S → Fin q) (name : Fin q ≃ DuplicateName N Q T)
    (C : ℝ) (g : DuplicateGroup Q T) (b : Fin 2) (i : Fin q) (hi : copyOf (name i) = some (g,b))
    (x : M) (hx : x ∈ goodCopy (fun s => tsupport (χ s)) target name g b) :
    donorStrength χ target C i x = C := by
  have hprod : (∏ s ∈ (Finset.univ.filter fun s => target s = i), (1 - χ s x)) = 1 := by
    apply Finset.prod_eq_one
    intro s hs
    have he := (Finset.mem_filter.mp hs).2
    have hz : χ s x = 0 := by
      by_contra h
      exact hx ⟨s,subset_tsupport _ h,by simpa only [he] using hi⟩
    simp [hz]
  rw [donorStrength,hprod]
  ring

/-- Reconstruction and cancellation of the differentiated strength for
actual named funding slots of both copies and the explicit smooth switch. -/
theorem actual_donor_payment (χ : S → M → ℝ) (target : S → Fin q)
    (name : Fin q ≃ DuplicateName N Q T) (receiver : Fin q → Fin 2) (g : DuplicateGroup Q T)
    (slot : Fin 2 → Fin q) (hslot : ∀ b, copyOf (name (slot b)) = some (g,b)) (C : ℝ) :
    let W := fun s => tsupport (χ s)
    ∀ θ : SmoothPartitionOfUnity (Fin 2) J M (typeSites W target receiver g.1),
      θ.IsSubordinate (goodCopy W target name g) →
      ∀ f : M → F, support f ⊆ typeSites W target receiver g.1 →
        (∀ x, ∑ b, donorStrength χ target C (slot b) x • (θ b x • f x) = C • f x) ∧
        ∀ b x, (mvfderiv J (donorStrength χ target C (slot b)) x).smulRight (θ b x • f x) = 0 := by
  intro W θ hθ f hf
  let strength := fun b => donorStrength χ target C (slot b)
  have hp (b : Fin 2) (x : M) (hx : x ∈ goodCopy W target name g b) : strength b x = C :=
    donorStrength_on_good χ target name C g b (slot b) (hslot b) x hx
  exact ⟨sum_copy_strength_eq θ hθ f hf strength C hp,
    copy_strength_differential_term_eq_zero θ hθ f strength C
      (goodCopy_open W (fun _ => isClosed_tsupport _) target name g) hp⟩

end CommonPartition

end CriticalEmbedding.Incidence.ActualCopies
