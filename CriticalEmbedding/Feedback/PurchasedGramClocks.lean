import CriticalEmbedding.Convergence.PhysicalForcingSeedBudget

/-!
# Ordered forcing on the clocks of the actual visits

Every index, including the mean, keeps its original material label.
Separate a high-order part and a small remainder before taking the
Gram product. The decomposition retains both orders of a cross term
and includes its tail-tail contribution exactly once.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1
open Installation.NativeAccelerationJets CriticalEmbedding.Phase1 Correction.IntegerCarriers

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Op" => X →L[ℝ] Y
local notation "Form" => ChartForm X
local notation "Label" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

private abbrev purchasedMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev purchasedMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev purchasedMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] purchasedMapNorm purchasedMapSeminorm purchasedMapSpace

private abbrev purchasedMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev purchasedMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := purchasedMapNorm A B
  infer_instance

attribute [local instance 2300] purchasedMapOpNorm purchasedMapTopology

private abbrev purchasedDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] purchasedDualSeminorm

private abbrev purchasedFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev purchasedFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] purchasedFormNorm purchasedFormSeminorm

private abbrev purchasedFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] purchasedFormSpace

private abbrev purchasedStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] purchasedStressReaderNorm

private abbrev purchasedGramTargetTopology (n : ℕ) :
    TopologicalSpace ((E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n)) :=
  purchasedMapTopology (E n →L[ℝ] E (criticalDim n)) (ChartForm (E n))

attribute [local instance 2400] purchasedGramTargetTopology

/-- A full pair at each slot. The label of the mean is zero. -/
abbrev PurchasedClocks (n count : ℕ) :=
  E n → Option (Fin count) → (E n →L[ℝ] E (criticalDim n)) × (E n →L[ℝ] E (criticalDim n))

def PurchasedClockJets {count : ℕ} (N : ℕ) (ell : Pos) (U Z : Set X)
    (F : PurchasedClocks n count) (fee : Option (Fin count) → ℝ) : Prop :=
  ∀ i, ForcingJet N ell U Z (fun x => (F x i).1) (fee i) ∧
    ForcingJet N ell U Z (fun x => (F x i).2) (fee i)

private def purchasedGramReader {n : ℕ} :
    (E n →L[ℝ] E (criticalDim n)) →L[ℝ] (E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n) :=
  (LinearMap.mk₂ ℝ (fun (A B : E n →L[ℝ] E (criticalDim n)) ↦
    (innerSL ℝ (E := E (criticalDim n))).bilinearComp A B)
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_left])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_left])
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_right])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_right])).toContinuousBilinearMap

/-- Fix both normed spaces before opening the bound on an operator.
In particular the target of the outer map is itself an operator space. -/
private theorem purchased_map_bound (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →L[ℝ] B) {c : ℝ} (nonneg : 0 ≤ c)
    (bound : ∀ x : A, ‖f x‖ ≤ c*‖x‖) :
    @Norm.norm _ (purchasedMapOpNorm A B) f ≤ c :=
  ContinuousLinearMap.opNorm_le_bound f nonneg bound

private theorem purchased_gram_norm :
    @Norm.norm _ (purchasedMapOpNorm Op (Op →L[ℝ] Form)) (purchasedGramReader (n:=n)) ≤ 1 := by
  refine @purchased_map_bound Op (Op →L[ℝ] Form)
    (purchasedMapNorm X Y) (purchasedMapSpace X Y)
    (purchasedMapNorm Op Form) (purchasedMapSpace Op Form)
    (purchasedGramReader (n:=n)) 1 zero_le_one ?_
  intro A
  refine @purchased_map_bound Op Form
    (purchasedMapNorm X Y) (purchasedMapSpace X Y)
    (purchasedFormNorm X) (purchasedFormSpace X)
    (purchasedGramReader A) (1*‖A‖) (by positivity) ?_
  intro B
  refine purchased_map_bound X (StrongDual ℝ X) (purchasedGramReader A B)
    (c:=1*‖A‖*‖B‖) (by positivity) ?_
  intro u
  refine purchased_map_bound X ℝ (purchasedGramReader A B u)
    (c:=1*‖A‖*‖B‖*‖u‖) (by positivity) ?_
  intro v
  change ‖inner ℝ (A u) (B v)‖ ≤ 1*‖A‖*‖B‖*‖u‖*‖v‖
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (A.le_opNorm _) (B.le_opNorm _)
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

private def purchasedGramAtom (a b m : Label) (L R : Op × Op) : Form × Form := by
  classical
  let ac := purchasedGramReader L.1 R.1
  let bd := purchasedGramReader L.2 R.2
  let bc := purchasedGramReader L.2 R.1
  let ad := purchasedGramReader L.1 R.2
  exact ((if a-b = m then (1/2:ℝ) • (ac+bd) else 0) +
         (if a+b = m then (1/2:ℝ) • (ac-bd) else 0),
         (if a-b = m then (1/2:ℝ) • (bc-ad) else 0) +
         (if a+b = m then (1/2:ℝ) • (bc+ad) else 0))

private theorem purchased_gram_atom_split (a b m : Label)
    (E₁ T₁ E₂ T₂ : Op × Op) :
    purchasedGramAtom a b m (E₁+T₁) (E₂+T₂) =
      purchasedGramAtom a b m E₁ E₂ +
      (purchasedGramAtom a b m (E₁+T₁) T₂ + purchasedGramAtom a b m T₁ E₂) := by
  classical
  by_cases hd : a-b = m <;> by_cases hs : a+b = m <;> apply Prod.ext <;>
    simp only [purchasedGramAtom,hd,hs,if_true,if_false,Prod.fst_add,Prod.snd_add,map_add,
      ContinuousLinearMap.add_apply,smul_add,smul_sub] <;> abel

private theorem purchased_gram_half {N : ℕ} {ell : Pos} {U Z : Set X} (ho : IsOpen U) (hz : Z ⊆ U)
    {f : X → Form} {c : ℝ} (test : Prop) [Decidable test] (raw : ForcingJet N ell U Z f (c+c)) :
    ForcingJet N ell U Z (fun y ↦ if test then (1/2:ℝ) • f y else 0) (if test then c else 0) := by
  by_cases h : test
  · simp only [if_pos h]
    have result := ForcingJet.scale ho hz (1/2) raw
    have fee : |(1/2:ℝ)| *(c+c) = c := by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; ring
    rw [fee] at result
    exact result
  · simp only [if_neg h]
    exact ForcingJet.zero

private theorem purchased_gram_atom_jet {N : ℕ} {ell : Pos} {U Z : Set X}
    (ho : IsOpen U) (hz : Z ⊆ U) (a b m : Label)
    (F G : X → Op × Op) (p q : ℝ)
    (left : ForcingJet N ell U Z (fun x => (F x).1) p ∧ ForcingJet N ell U Z (fun x => (F x).2) p)
    (right : ForcingJet N ell U Z (fun x => (G x).1) q ∧ ForcingJet N ell U Z (fun x => (G x).2) q) :
    let cost := (2:ℝ)^N*p*q
    let fee := (if a-b = m then cost else 0)+(if a+b = m then cost else 0)
    let out := fun x => purchasedGramAtom a b m (F x) (G x)
    ForcingJet N ell U Z (fun x => (out x).1) fee ∧
      ForcingJet N ell U Z (fun x => (out x).2) fee := by
  intro cost fee out
  have ac := ForcingJet.bilinear ho hz purchasedGramReader purchased_gram_norm left.1 right.1
  have bd := ForcingJet.bilinear ho hz purchasedGramReader purchased_gram_norm left.2 right.2
  have bc := ForcingJet.bilinear ho hz purchasedGramReader purchased_gram_norm left.2 right.1
  have ad := ForcingJet.bilinear ho hz purchasedGramReader purchased_gram_norm left.1 right.2
  exact ⟨ForcingJet.add ho hz (purchased_gram_half ho hz (a-b=m) (ForcingJet.add ho hz ac bd))
      (purchased_gram_half ho hz (a+b=m) (ForcingJet.sub ho hz ac bd)),
    ForcingJet.add ho hz (purchased_gram_half ho hz (a-b=m) (ForcingJet.sub ho hz bc ad))
      (purchased_gram_half ho hz (a+b=m) (ForcingJet.add ho hz bc ad))⟩

variable {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
  {pc : WeightCarrierTable C}
  (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
  (kc : LiftedWeightCarriers pc (κ →₀ ℤ))

/-- Keep the actual slot multiplicities and resonances for two
independent ordered lists of clock pairs. -/
def purchasedClockGram (F : PurchasedClocks n A.count) (G : PurchasedClocks n B.count)
    (x : X) (m : Label) : Form × Form := by
  classical
  let label := jointVelocityLabels ka kb
  let I := Option (Fin A.count) ⊕ Option (Fin B.count)
  let L : I → Op × Op := Sum.elim (F x) (fun _ => 0)
  let R : I → Op × Op := Sum.elim (fun _ => 0) (G x)
  exact ∑ i, ∑ j, purchasedGramAtom (label i) (label j) m (L i) (R j)

theorem purchased_clock_gram_full (ob : OpenPartialHomeomorph M X) (x : X) (m : Label) :
    purchasedClockGram ka kb (fullIntegerVelocityOperators pa ob)
      (fullIntegerVelocityOperators pb ob) x m = integerGramBinary ka kb ob x m := rfl

theorem purchased_clock_gram_split
    (F E₁ T₁ : PurchasedClocks n A.count) (G E₂ T₂ : PurchasedClocks n B.count)
    (x : X) (m : Label) (first : ∀ i, F x i = E₁ x i + T₁ x i)
    (second : ∀ j, G x j = E₂ x j + T₂ x j) :
    purchasedClockGram ka kb F G x m = purchasedClockGram ka kb E₁ E₂ x m +
      (purchasedClockGram ka kb F T₂ x m + purchasedClockGram ka kb T₁ E₂ x m) := by
  classical
  let I := Option (Fin A.count) ⊕ Option (Fin B.count)
  let L : PurchasedClocks n A.count → I → Op × Op := fun U => Sum.elim (U x) (fun _ => 0)
  let R : PurchasedClocks n B.count → I → Op × Op := fun U => Sum.elim (fun _ => 0) (U x)
  have left (i : I) : L F i = L E₁ i + L T₁ i := by
    cases i with
    | inl i => exact first i
    | inr i => exact (zero_add _).symm
  have right (i : I) : R G i = R E₂ i + R T₂ i := by
    cases i with
    | inl i => exact (zero_add _).symm
    | inr i => exact second i
  let label := jointVelocityLabels ka kb
  dsimp only [purchasedClockGram]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change purchasedGramAtom (label i) (label j) m (L F i) (R G j) =
    purchasedGramAtom (label i) (label j) m (L E₁ i) (R E₂ j) +
    (purchasedGramAtom (label i) (label j) m (L F i) (R T₂ j) +
      purchasedGramAtom (label i) (label j) m (L T₁ i) (R E₂ j))
  rw [left,right,purchased_gram_atom_split]

/-- The price is the original resonance price, including both signs
when the same indices contribute to both tests. -/
theorem purchased_clock_gram_jet {N : ℕ} {ell : Pos} {U Z : Set X}
    (ho : IsOpen U) (hz : Z ⊆ U)
    (F : PurchasedClocks n A.count) (G : PurchasedClocks n B.count)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ)
    (hf : PurchasedClockJets N ell U Z F a) (hg : PurchasedClockJets N ell U Z G b) (m : Label) :
    let H := fun x => purchasedClockGram ka kb F G x m
    let bill := integerGramSourcePrice ka kb N a b m
    ForcingJet N ell U Z (fun x => (H x).1) bill ∧ ForcingJet N ell U Z (fun x => (H x).2) bill := by
  classical
  intro H bill
  let I := Option (Fin A.count) ⊕ Option (Fin B.count)
  let label := jointVelocityLabels ka kb
  let l : I → ℝ := Sum.elim a (fun _ => 0)
  let r : I → ℝ := Sum.elim (fun _ => 0) b
  let L (i : I) (x : X) : Op × Op := Sum.elim (F x) (fun _ => 0) i
  let R (j : I) (x : X) : Op × Op := Sum.elim (fun _ => 0) (G x) j
  have left (i : I) : ForcingJet N ell U Z (fun x => (L i x).1) (l i) ∧
      ForcingJet N ell U Z (fun x => (L i x).2) (l i) := by
    cases i with
    | inl t => exact hf t
    | inr _ => exact ⟨ForcingJet.zero,ForcingJet.zero⟩
  have right (j : I) : ForcingJet N ell U Z (fun x => (R j x).1) (r j) ∧
      ForcingJet N ell U Z (fun x => (R j x).2) (r j) := by
    cases j with
    | inl _ => exact ⟨ForcingJet.zero,ForcingJet.zero⟩
    | inr t => exact hg t
  let atom := fun i j x => purchasedGramAtom (label i) (label j) m (L i x) (R j x)
  let cost (i j : I) := (2:ℝ)^N*l i*r j
  let price (i j : I) :=
    (if label i-label j = m then cost i j else 0)+(if label i+label j = m then cost i j else 0)
  have pair (i j : I) := purchased_gram_atom_jet ho hz (label i) (label j) m (L i) (R j)
    (l i) (r j) (left i) (right j)
  have all (f : I → I → X → Form) (paid : ∀ i j, ForcingJet N ell U Z (f i j) (price i j)) :
      ForcingJet N ell U Z (fun x => ∑ i, ∑ j, f i j x) bill :=
    ForcingJet.sum ho hz Finset.univ _ _ fun i _ =>
      ForcingJet.sum ho hz Finset.univ _ _ fun j _ => paid i j
  have re := all (fun i j x => (atom i j x).1) (fun i j => (pair i j).1)
  have im := all (fun i j x => (atom i j x).2) (fun i j => (pair i j).2)
  simp only [H,purchasedClockGram,Prod.fst_sum,Prod.snd_sum]
  exact ⟨re,im⟩

/-- The left and right arguments are separate to preserve the order
of the two tangent tests in each cross term. -/
def purchasedOrderedClocks (F F' : PurchasedClocks n A.count)
    (G G' : PurchasedClocks n B.count) (H H' : PurchasedClocks n C.count)
    (x : X) (m : Label) : Fin 3 → Form × Form
  | 0 => -purchasedClockGram ka ka F F' x m
  | 1 => -(purchasedClockGram ka kb F G' x m + purchasedClockGram kb ka G F' x m)
  | 2 => -(purchasedClockGram ka kc F H' x m + purchasedClockGram kc ka H F' x m +
      purchasedClockGram kb kb G G' x m)

def purchasedOrderedPrice (N : ℕ)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ) (m : Label) : Fin 3 → ℝ
  | 0 => integerGramSourcePrice ka ka N a a' m
  | 1 => integerGramSourcePrice ka kb N a b' m + integerGramSourcePrice kb ka N b a' m
  | 2 => integerGramSourcePrice ka kc N a c' m + integerGramSourcePrice kc ka N c a' m +
      integerGramSourcePrice kb kb N b b' m

theorem purchased_ordered_clocks_split (ob : OpenPartialHomeomorph M X)
    (E₁ T₁ : PurchasedClocks n A.count) (E₂ T₂ : PurchasedClocks n B.count)
    (E₃ T₃ : PurchasedClocks n C.count) (x : X) (m : Label) (i : Fin 3) :
    let F := fullIntegerVelocityOperators pa ob
    let G := fullIntegerVelocityOperators pb ob
    let H := fullIntegerVelocityOperators pc ob
    let Q := purchasedOrderedClocks ka kb kc
    (∀ s, F x s = E₁ x s+T₁ x s) →
    (1 ≤ i.val → ∀ s, G x s = E₂ x s+T₂ x s) →
    (2 ≤ i.val → ∀ s, H x s = E₃ x s+T₃ x s) →
    quarticIntegerBinary ka kb kc ob x m i = Q E₁ E₁ E₂ E₂ E₃ E₃ x m i +
      (Q F T₁ G T₂ H T₃ x m i + Q T₁ E₁ T₂ E₂ T₃ E₃ x m i) := by
  intro F G H Q one two three
  fin_cases i
  · have self := purchased_clock_gram_split ka ka F E₁ T₁ F E₁ T₁ x m one one
    change -purchasedClockGram ka ka F F x m = _
    rw [self]
    simp only [Q,purchasedOrderedClocks]
    abel
  · have ab := purchased_clock_gram_split ka kb F E₁ T₁ G E₂ T₂ x m one (two le_rfl)
    have ba := purchased_clock_gram_split kb ka G E₂ T₂ F E₁ T₁ x m (two le_rfl) one
    change -(purchasedClockGram ka kb F G x m + purchasedClockGram kb ka G F x m) = _
    rw [ab,ba]
    simp only [Q,purchasedOrderedClocks]
    abel
  · have ac := purchased_clock_gram_split ka kc F E₁ T₁ H E₃ T₃ x m one (three le_rfl)
    have ca := purchased_clock_gram_split kc ka H E₃ T₃ F E₁ T₁ x m (three le_rfl) one
    have bb := purchased_clock_gram_split kb kb G E₂ T₂ G E₂ T₂ x m (two (by decide)) (two (by decide))
    change -(purchasedClockGram ka kc F H x m + purchasedClockGram kc ka H F x m +
      purchasedClockGram kb kb G G x m) = _
    rw [ac,ca,bb]
    simp only [Q,purchasedOrderedClocks]
    abel

theorem purchased_ordered_clocks_jet {N : ℕ} {ell : Pos} {U Z : Set X}
    (ho : IsOpen U) (hz : Z ⊆ U)
    (F F' : PurchasedClocks n A.count) (G G' : PurchasedClocks n B.count)
    (H H' : PurchasedClocks n C.count)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ) (m : Label) (i : Fin 3)
    (fa : PurchasedClockJets N ell U Z F a) (fa' : PurchasedClockJets N ell U Z F' a')
    (gb : 1 ≤ i.val → PurchasedClockJets N ell U Z G b)
    (gb' : 1 ≤ i.val → PurchasedClockJets N ell U Z G' b')
    (hc : 2 ≤ i.val → PurchasedClockJets N ell U Z H c)
    (hc' : 2 ≤ i.val → PurchasedClockJets N ell U Z H' c') :
    let Q := fun x => purchasedOrderedClocks ka kb kc F F' G G' H H' x m i
    let fee := purchasedOrderedPrice ka kb kc N a a' b b' c c' m i
    ForcingJet N ell U Z (fun x => (Q x).1) fee ∧
    ForcingJet N ell U Z (fun x => (Q x).2) fee := by
  fin_cases i
  · have aa := purchased_clock_gram_jet ka ka ho hz F F' a a' fa fa' m
    exact ⟨ForcingJet.neg ho hz aa.1,ForcingJet.neg ho hz aa.2⟩
  · have ab := purchased_clock_gram_jet ka kb ho hz F G' a b' fa (gb' le_rfl) m
    have ba := purchased_clock_gram_jet kb ka ho hz G F' b a' (gb le_rfl) fa' m
    exact ⟨ForcingJet.neg ho hz (ForcingJet.add ho hz ab.1 ba.1),
      ForcingJet.neg ho hz (ForcingJet.add ho hz ab.2 ba.2)⟩
  · have ac := purchased_clock_gram_jet ka kc ho hz F H' a c' fa (hc' le_rfl) m
    have ca := purchased_clock_gram_jet kc ka ho hz H F' c a' (hc le_rfl) fa' m
    have bb := purchased_clock_gram_jet kb kb ho hz G G' b b' (gb (by decide)) (gb' (by decide)) m
    exact ⟨ForcingJet.neg ho hz (ForcingJet.add ho hz (ForcingJet.add ho hz ac.1 ca.1) bb.1),
      ForcingJet.neg ho hz (ForcingJet.add ho hz (ForcingJet.add ho hz ac.2 ca.2) bb.2)⟩


local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)

/-- Folding uses the same two Jacobians, cutoff and signed sine
convention as the actual source supplied to the mixed inverse. -/
def purchasedOrderedRows (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3) (mask : X → ℝ)
    (F F' : PurchasedClocks n A.count) (G G' : PurchasedClocks n B.count)
    (H H' : PurchasedClocks n C.count) : Rows :=
  let R := (ob : M → X) ∘ (e.symm : X → M)
  let read := fun (y : X) (L : Form) =>
    mask y • integerFeedbackStressRead j (L.bilinearComp (fderiv ℝ R y) (fderiv ℝ R y))
  let Q := purchasedOrderedClocks ka kb kc F F' G G' H H'
  (fun y => read y ((Q (R y) m i).1 + (Q (R y) (-m) i).1),
   fun y => read y ((Q (R y) (-m) i).2 - (Q (R y) m i).2))

private theorem purchased_read_folded_add (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (L : X →L[ℝ] X) (t : ℝ) (P N P₁ N₁ P₂ N₂ P₃ N₃ : Form × Form)
    (pos : P = P₁+(P₂+P₃)) (neg : N = N₁+(N₂+N₃)) :
    let read := fun G : Form => t • integerFeedbackStressRead j (G.bilinearComp L L)
    read (P.1+N.1) = read (P₁.1+N₁.1) + (read (P₂.1+N₂.1)+read (P₃.1+N₃.1)) ∧
    read (N.2-P.2) = read (N₁.2-P₁.2) + (read (N₂.2-P₂.2)+read (N₃.2-P₃.2)) := by
  intro read
  have linear (U V : Form) : read (U+V) = read U + read V := by
    have eq : (U+V).bilinearComp L L = U.bilinearComp L L + V.bilinearComp L L := by
      ext x y
      simp only [ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.add_apply]
    dsimp only [read]
    rw [eq,map_add,smul_add]
  rw [pos,neg]
  simp only [Prod.fst_add,Prod.snd_add]
  constructor
  · rw [show P₁.1+(P₂.1+P₃.1)+(N₁.1+(N₂.1+N₃.1)) =
        P₁.1+N₁.1+((P₂.1+N₂.1)+(P₃.1+N₃.1)) by abel,
      linear,linear (P₂.1+N₂.1)]
  · rw [show N₁.2+(N₂.2+N₃.2)-(P₁.2+(P₂.2+P₃.2)) =
        N₁.2-P₁.2+((N₂.2-P₂.2)+(N₃.2-P₃.2)) by abel,linear,linear (N₂.2-P₂.2)]

/-- Only points where the cutoff is live need the actual clock
identities. Both source functions agree everywhere after extension. -/
theorem purchased_ordered_rows_split (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3) (mask : X → ℝ)
    (E₁ T₁ : PurchasedClocks n A.count) (E₂ T₂ : PurchasedClocks n B.count)
    (E₃ T₃ : PurchasedClocks n C.count) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let F := fullIntegerVelocityOperators pa ob
    let G := fullIntegerVelocityOperators pb ob
    let H := fullIntegerVelocityOperators pc ob
    let Q := purchasedOrderedRows ka kb kc j e ob m i mask
    let early := Q E₁ E₁ E₂ E₂ E₃ E₃
    let tail := Q F T₁ G T₂ H T₃ + Q T₁ E₁ T₂ E₂ T₃ E₃
    let raw := quarticFoldedSourceRows j ka kb kc e ob m i mask
    (∀ y, mask y ≠ 0 → ∀ s, F (R y) s = E₁ (R y) s + T₁ (R y) s) →
    (1 ≤ i.val → ∀ y, mask y ≠ 0 → ∀ s, G (R y) s = E₂ (R y) s + T₂ (R y) s) →
    (2 ≤ i.val → ∀ y, mask y ≠ 0 → ∀ s, H (R y) s = E₃ (R y) s + T₃ (R y) s) →
    raw = early + tail ∧
      (∀ y, mask y = 0 → early.1 y = 0 ∧ early.2 y = 0 ∧ tail.1 y = 0 ∧ tail.2 y = 0) := by
  intro R F G H Q early tail raw first second third
  have off (y : X) (hy : mask y = 0) :
      early.1 y = 0 ∧ early.2 y = 0 ∧ tail.1 y = 0 ∧ tail.2 y = 0 := by
    simp only [early,tail,Q,purchasedOrderedRows,Prod.fst_add,Prod.snd_add,Pi.add_apply,hy,
      zero_smul,zero_add,and_self]
  have point (y : X) : raw.1 y = early.1 y + tail.1 y ∧ raw.2 y = early.2 y + tail.2 y := by
    by_cases hy : mask y = 0
    · obtain ⟨u,v,w,x⟩ := off y hy
      simp only [raw,quarticFoldedSourceRows,hy,zero_smul,u,v,w,x,zero_add,and_self]
    have split (l : Label) :=
      purchased_ordered_clocks_split ka kb kc ob E₁ T₁ E₂ T₂ E₃ T₃ (R y) l i
        (first y hy) (fun h => second h y hy) (fun h => third h y hy)
    exact purchased_read_folded_add j (fderiv ℝ R y) (mask y) _ _ _ _ _ _ _ _ (split m) (split (-m))
  exact ⟨Prod.ext (funext fun y => (point y).1) (funext fun y => (point y).2),off⟩

/-- Price of one signed folded pair on the actual solving chart. -/
def purchasedFoldedPrice (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ) (m : Label) (i : Fin 3) (T P : ℝ) : ℝ :=
  let Q : (κ →₀ ℤ) → Fin 3 → ℝ := purchasedOrderedPrice ka kb kc N a a' b b' c c'
  (2:ℝ)^N*P*(‖integerFeedbackStressRead j‖*(forcingTransitionPrice T N*(Q m i+Q (-m) i)))

theorem purchased_ordered_rows_jet (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3) (mask : X → ℝ)
    (F F' : PurchasedClocks n A.count) (G G' : PurchasedClocks n B.count)
    (H H' : PurchasedClocks n C.count)
    {N : ℕ} {ell : Pos} (one : (ell:ℝ) ≤ 1) {U Ω Z : Set X}
    (openU : IsOpen U) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ) (T P : ℝ) (positive : 0 ≤ T)
    (cutoff : ForcingJet N ell Ω Z mask P) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let seed := purchasedFoldedPrice ka kb kc j N a a' b b' c c' m i T P
    let rows := purchasedOrderedRows ka kb kc j e ob m i mask F F' G G' H H'
    ContDiffOn ℝ ∞ R Ω → MapsTo R Ω U →
    (∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k) →
    PurchasedClockJets N ell U (R '' Z) F a → PurchasedClockJets N ell U (R '' Z) F' a' →
    (1 ≤ i.val → PurchasedClockJets N ell U (R '' Z) G b) →
    (1 ≤ i.val → PurchasedClockJets N ell U (R '' Z) G' b') →
    (2 ≤ i.val → PurchasedClockJets N ell U (R '' Z) H c) →
    (2 ≤ i.val → PurchasedClockJets N ell U (R '' Z) H' c') →
    ForcingJet N ell Ω Z rows.1 seed ∧ ForcingJet N ell Ω Z rows.2 seed := by
  intro R seed rows reg maps transition fa fa' gb gb' hc hc'
  have obs : R '' Z ⊆ U := by rintro _ ⟨z,hz,rfl⟩; exact maps (inside hz)
  have priced (l : Label) := purchased_ordered_clocks_jet ka kb kc openU obs
    F F' G G' H H' a a' b b' c c' l i fa fa' gb gb' hc hc'
  let L := integerFeedbackStressRead j
  let pay := fun (V : X → Form) («D» : ℝ) (bound : ForcingJet N ell U (R '' Z) V «D») =>
    ForcingJet.product openΩ inside cutoff (ForcingJet.linear openΩ inside L
      (ForcingJet.pullback openU openΩ inside R reg maps one T positive transition bound))
  have left := pay _ _ (ForcingJet.add openU obs (priced m).1 (priced (-m)).1)
  have right := pay _ _ (ForcingJet.sub openU obs (priced (-m)).2 (priced m).2)
  have re : ForcingJet N ell Ω Z rows.1 seed := left
  have im : ForcingJet N ell Ω Z rows.2 seed := by
    dsimp only [seed,purchasedFoldedPrice]
    rw [add_comm (purchasedOrderedPrice ka kb kc N a a' b b' c c' m i)
      (purchasedOrderedPrice ka kb kc N a a' b b' c c' (-m) i)]
    exact right
  exact ⟨re,im⟩

/-- Assemble the same two source pairs at different purchased orders
and widths. The two low-order ordered terms are added before passing
the remainder to a solver. A strictly positive seed, when needed, can
be chosen above the displayed bound even for an identically zero row. -/
theorem purchased_split_inputs {Ω Z₁ Z₂ K : Set X} {ell₁ ell₂ : Pos} {N₁ N₂ : ℕ}
    {a b c : ℝ} {raw early cross reverse : Rows} {mask : X → ℝ}
    (openΩ : IsOpen Ω) (inside : Z₂ ⊆ Ω)
    (off : ∀ y ∈ Ω, y ∉ K → mask y = 0)
    (support : raw = early + (cross + reverse) ∧
      (∀ y, mask y = 0 → early.1 y = 0 ∧ early.2 y = 0 ∧
        (cross+reverse).1 y = 0 ∧ (cross+reverse).2 y = 0))
    (prefixJet : ForcingJet N₁ ell₁ Ω Z₁ early.1 a ∧ ForcingJet N₁ ell₁ Ω Z₁ early.2 a)
    (forward : ForcingJet N₂ ell₂ Ω Z₂ cross.1 b ∧ ForcingJet N₂ ell₂ Ω Z₂ cross.2 b)
    (reverseJet : ForcingJet N₂ ell₂ Ω Z₂ reverse.1 c ∧ ForcingJet N₂ ell₂ Ω Z₂ reverse.2 c) :
    let tail := cross + reverse
    (∀ y ∈ Ω, raw.1 y = early.1 y + tail.1 y ∧ raw.2 y = early.2 y + tail.2 y) ∧
    (∀ A ≥ a, IntegerReturnInput Ω Z₁ K ell₁ N₁ A early) ∧
    (∀ B ≥ b+c, IntegerReturnInput Ω Z₂ K ell₂ N₂ B tail) ∧
    ForcingJet N₂ ell₂ Ω Z₂ tail.1 (b+c) ∧ ForcingJet N₂ ell₂ Ω Z₂ tail.2 (b+c) := by
  intro tail
  have re : ForcingJet N₂ ell₂ Ω Z₂ tail.1 (b+c) := ForcingJet.add openΩ inside forward.1 reverseJet.1
  have im : ForcingJet N₂ ell₂ Ω Z₂ tail.2 (b+c) := ForcingJet.add openΩ inside forward.2 reverseJet.2
  refine ⟨?_,?_,?_,re,im⟩
  · intro y _
    rw [support.1]
    exact ⟨rfl,rfl⟩
  · intro x bound
    refine ⟨prefixJet.1.smooth,prefixJet.2.smooth,?_,fun k hk z hz =>
      ⟨(prefixJet.1.budget.2.2 k hk z hz).trans bound,(prefixJet.2.budget.2.2 k hk z hz).trans bound⟩⟩
    intro y hy gone
    obtain ⟨u,v,_⟩ := support.2 y (off y hy gone)
    exact ⟨u,v⟩
  · intro x bound
    exact ⟨re.smooth,im.smooth,fun y hy gone => (support.2 y (off y hy gone)).2.2,
      fun k hk z hz => ⟨(re.budget.2.2 k hk z hz).trans bound,(im.budget.2.2 k hk z hz).trans bound⟩⟩

#print axioms purchased_clock_gram_full
#print axioms purchased_clock_gram_split
#print axioms purchased_clock_gram_jet
#print axioms purchased_ordered_clocks_split
#print axioms purchased_ordered_clocks_jet
#print axioms purchased_ordered_rows_split
#print axioms purchased_ordered_rows_jet
#print axioms purchased_split_inputs

end CriticalEmbedding.Convergence
end
