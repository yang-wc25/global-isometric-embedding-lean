import CriticalEmbedding.Coefficients.RewrittenLongSupport

/-! Identification of the sparse sample with the physical funded frame
on every coordinate used by any held square. An enabled bank's unused
fallback can carry an arbitrary auxiliary first. Its entire row and
column vanish for all formal combinations on this graph. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.RegisteredShort Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {A L I₀ Q T U V M E H : Type*} [Fintype A] [Fintype L] [Fintype I₀] [Fintype Q] [Fintype T]
  [Fintype U] [Fintype V] {inc : L → A → Prop} [Fintype (Edge inc)] {m n p f v q : ℕ}

def live (enabled : Fin 2 → Prop) : FundingVertex L A I₀ Q T m → Prop
  | .inl (.inr (.inr (.inr z))) => ¬ enabled z.1
  | _ => True

theorem first_zero_outside_live (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : FullName (Name inc I₀) Q T) (v : FundingVertex L A I₀ Q T m) (hv : ¬ live enabled v) :
    tableFirst layout enabled (old c) (fallback c) name v = 0 := by
  rcases v with (l | (a | (i | ⟨d,z⟩))) | b <;> try exact (hv trivial).elim
  have hd : enabled d := Classical.not_not.mp hv
  rcases name with (a | (j | i)) | ⟨a,j⟩
  · simp [tableFirst,old,oldReading,expandName,namedFirst,elementaryCoordinate]
  · simp [tableFirst,old,oldReading,expandName,namedFirst,elementaryCoordinate]
  · simp [tableFirst,old,oldReading,expandName,namedFirst,elementaryCoordinate]
  · by_cases ha : enabled a
    · simp [tableFirst,ha]
    · have had : a ≠ d := fun h => ha (h ▸ hd)
      simp [tableFirst,ha,fallback,oldReading,expandName,namedFirst,elementaryCoordinate,had]

theorem funded_columns_live (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T) (w : Fin q → ℝ) :
    columnSet (combination (fundedSquares layout enabled c name) w) ⊆ {i | live enabled i} := by
  rintro j ⟨i,hi⟩
  by_contra hn
  apply hi
  change (∑ k, w k • fundedSquares layout enabled c name k) i j = 0
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  change w k * (_ * tableFirst layout enabled (old c) (fallback c) (name k) j) = 0
  rw [first_zero_outside_live _ _ _ _ _ hn,mul_zero,mul_zero]

section EqualColumns

variable {B K : Type*} [Fintype B]

theorem evaluate_on_columns {a : ℕ} (P R : Matrix (Fin a) B ℝ) (Z : Matrix B B ℝ) (hs : Z.IsSymm)
    (he : ∀ i ∈ columnSet Z, P.col i = R.col i) : evaluate P Z = evaluate R Z := by
  have right : Z*P.transpose = Z*R.transpose := by
    ext i k
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ columnSet Z
    · exact congrArg (fun a => Z i j * a) (congrFun (he j hj) k)
    · simp [zero_off_columnSet Z hj i]
  have left : P*Z = R*Z := by
    ext k i
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ columnSet Z
    · exact congrArg (fun a => a * Z j i) (congrFun (he j hj) k)
    · have hj' : Z j i = 0 := (hs.apply j i).symm.trans (zero_off_columnSet Z hj i)
      simp [hj']
  change P*Z*P.transpose = R*Z*R.transpose
  calc
    _ = (R*Z)*P.transpose := by rw [left]
    _ = R*(Z*P.transpose) := Matrix.mul_assoc _ _ _
    _ = R*(Z*R.transpose) := by rw [right]
    _ = _ := (Matrix.mul_assoc _ _ _).symm

theorem kernel_on_columns (P R : Matrix K B ℝ) (S : Set B) (he : ∀ i ∈ S, P.col i = R.col i) :
    Funded.supportedFirstKernel P S = Funded.supportedFirstKernel R S := by
  have heq (u : B → ℝ) (hu : ∀ j ∉ S, u j = 0) : P.mulVec u = R.mulVec u := by
    funext k
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S
    · exact congrArg (fun a => a*u j) (congrFun (he j hj) k)
    · simp [hu j hj]
  ext u
  constructor
  · rintro ⟨h₀,h₁⟩
    exact ⟨(heq u h₁).symm.trans h₀,h₁⟩
  · rintro ⟨h₀,h₁⟩
    exact ⟨(heq u h₁).trans h₀,h₁⟩

end EqualColumns

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

/-- A registered scalar on one free row is that row's own nominated
atom. This is true for both the original and the enlarged inventory. -/
theorem physical_free_scalar {S : Type*} [Fintype S] (w : CharacterNumbers n U V (Bank n))
    (G : RawNames n S V V U → M → ℝ) (j : Free n S) :
    characterPhysicalFields w G (.inl (.inr j)) = G (.inr (.inr (.inr j))) := by
  funext x
  simp [characterPhysicalFields,numericalScalar,linearMaterialPotential,channel,characterReadingMatrix,
    registerCoefficientMatrix,Fintype.sum_sum_type,Pi.single_apply]

private def sharedChannel {O B J : Type*} : O ⊕ B ⊕ B → RegisteredNames O B B J
  | .inl i => .inl i
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr i) => .inr (.inr (.inl i))

private theorem numericalScalar_shared {B J K : Type*} [Fintype B] [Fintype J] [Fintype K]
    (w : CharacterNumbers n U V B) (P : RegisteredInputs V V U J → M → ℝ)
    (R : RegisteredInputs V V U K → M → ℝ) (hL : ∀ l, P (.inl l) = R (.inl l))
    (hR : ∀ r, P (.inr (.inl r)) = R (.inr (.inl r)))
    (hU : ∀ u, P (.inr (.inr (.inl u))) = R (.inr (.inr (.inl u))))
    (i : CharacterLine n ⊕ B ⊕ B) :
    numericalScalar w P (sharedChannel i) = numericalScalar w R (sharedChannel i) := by
  rcases i with i | (i | i) <;> funext x <;>
    simp [sharedChannel,numericalScalar,linearMaterialPotential,characterReadingMatrix,
      registerCoefficientMatrix,Fintype.sum_sum_type,hL,hR,hU]

private theorem effective_activated_supply {D : Type*} [Fintype D]
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : FundingVertex L A I₀ Q T m → D → ℝ) (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ)
    (active : SupplyName inc Q T → Prop) (raw : D ⊕ SupplyName inc Q T → M → ℝ)
    (s : SupplyName inc Q T) (hs : active s) :
    effectiveAtoms layout c g ρ θ active raw (.inr s) =
      scalar layout c (fun i => linearMaterialPotential (g i) (fun j => raw (.inl j)))
        ρ (fun i => raw (.inr (.inl i))) θ (fun a j => raw (.inr (.inr (a,j)))) (supplyRow s) := by
  simp only [effectiveAtoms,Sum.elim_inr,if_pos hs]

/-- Global equality of potentials on the visible vertices of one fixed
pattern. Thus their derivatives agree even if the pattern changes
at a nearby material point. -/
theorem live_material_potentials (pos : 0 < n) (w : CharacterNumbers n U V (Bank n))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (o : Option (OldLine n)) (en : Fin 2 → Prop)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) :
    let g := physicalWeights (I₀ := I₀) w
    let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
    let G := characterPhysicalFields w (fun i => raw (.inl i))
    let T := effectiveAtoms layout c g ρ θ (activeSupply o (fun a => ¬ en a)) raw
    let eff := characterPhysicalFields w (fun j => T (names j))
    let fields := rewrittenFundedFields layout (starFields o c G ρ (fun j => raw (.inr (.inl j)))) θ
      (fun a j => raw (.inr (.inr (a,j))))
    ∀ i, live en i → eff (vertexEmbedding o i) = fields i := by
  intro g names G T eff fields i hi
  let extended : Original n (I₀ ⊕ Edge (oldIncidence pos)) V U → M → ℝ := fun j => T (names j)
  let original : Original n I₀ V U → M → ℝ := fun j => raw (.inl j)
  have shared := numericalScalar_shared w extended original (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  let active := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬ en a)
  have paid (s : Supplies pos) (hs : active s) :=
    effective_activated_supply layout c g ρ θ active raw s hs
  rcases i with (l | (a | ((s | t) | z))) | ⟨a,j⟩
  · exact shared (.inl l.val)
  · change characterPhysicalFields w extended (.inl (.inr (.inl a))) =
      characterPhysicalFields w original (.inl (.inr (.inl a)))
    rw [physical_free_scalar,physical_free_scalar]
    rfl
  · change characterPhysicalFields w extended (.inl (.inr (.inr (.inl (.inl s))))) =
      characterPhysicalFields w original (.inl (.inr (.inr (.inl s))))
    rw [physical_free_scalar,physical_free_scalar]
    rfl
  · change characterPhysicalFields w extended (.inl (.inr (.inr (.inl (.inr t.val))))) = _
    rw [physical_free_scalar]
    exact paid (.inl t.val) t.property
  · obtain ⟨a,j⟩ := z
    change ¬ en a at hi
    change characterPhysicalFields w extended (.inl (.inr (.inr (.inr (a,j))))) = _
    rw [physical_free_scalar]
    exact paid (.inr (a,j)) hi
  · fin_cases a
    · exact shared (.inr (.inl j))
    · exact shared (.inr (.inr j))

#print axioms live_material_potentials

end CriticalEmbedding.Coefficients.FlagStarRows
