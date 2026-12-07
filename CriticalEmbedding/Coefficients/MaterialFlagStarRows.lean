import CriticalEmbedding.Coefficients.FlagStarElection

/-! The physical potential at a rewritten old edge is its original
shifted difference plus the line cutoff times its own supplementary
scalar. A retained line has its original edge rows. The deleted line's
incident row names become independent isolates. The names of the paid
banks, including their own fallback coordinates, are carried through. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Function Set Matrix Manifold Filter Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.MasterGroup Incidence.FundedBaseline Incidence.BaselineBlocks Continuation
open scoped Classical BigOperators ContDiff Topology

variable {L A I₀ Q T E H M : Type*} [Fintype L] [Fintype A] [Fintype I₀]
  [Fintype Q] [Fintype T] {inc : L → A → Prop} [Fintype (Edge inc)] {m n q : ℕ}

abbrev Kept (o : Option L) := {l : L // some l ≠ o}
abbrev KeptInc (inc : L → A → Prop) (o : Option L) (l : Kept o) (a : A) := inc l.val a
abbrev Moved (inc : L → A → Prop) (o : Option L) := {e : Edge inc // some e.val.1 = o}

def wholeEdge (o : Option L) (e : Edge (KeptInc inc o)) : Edge inc :=
  ⟨(e.val.1.val,e.val.2),e.property⟩

def keptScale (c : Edge inc → ℝ) (o : Option L) (e : Edge (KeptInc inc o)) := c (wholeEdge o e)

/-- Original names are kept in their physical order by this bijection.
Only old edge names on the removed line change their type. -/
def nameEquiv (o : Option L) : Name inc I₀ ≃ Name (KeptInc inc o) (I₀ ⊕ Moved inc o) where
  toFun
    | .inl a => .inl a
    | .inr (.inr i) => .inr (.inr (.inl i))
    | .inr (.inl e) =>
      if h : some e.val.1 = o then .inr (.inr (.inr ⟨e,h⟩))
      else .inr (.inl ⟨(⟨e.val.1,h⟩,e.val.2),e.property⟩)
  invFun
    | .inl a => .inl a
    | .inr (.inl e) => .inr (.inl (wholeEdge o e))
    | .inr (.inr (.inl i)) => .inr (.inr i)
    | .inr (.inr (.inr e)) => .inr (.inl e.val)
  left_inv := by
    rintro (a | (e | i))
    · rfl
    · by_cases h : some e.val.1 = o <;> simp [h,wholeEdge]
    · rfl
  right_inv := by
    rintro (a | (e | (i | e)))
    · rfl
    · simp [wholeEdge,e.val.1.property]
    · rfl
    · simp [e.property]

def fullEquiv (o : Option L) : FullName (Name inc I₀) Q T ≃ FullName (Name (KeptInc inc o) (I₀ ⊕ Moved inc o)) Q T :=
  Equiv.sumCongr (nameEquiv o) (Equiv.refl _)

private theorem fullEquiv_edge (o : Option L) (e : Edge inc) :
    fullEquiv (I₀ := I₀) (Q := Q) (T := T) o (.inl (.inr (.inl e))) =
      .inl (if h : some e.val.1 = o then .inr (.inr (.inr ⟨e,h⟩))
        else .inr (.inl ⟨(⟨e.val.1,h⟩,e.val.2),e.property⟩)) := rfl

def edgeScalar (c : Edge inc → ℝ) (G : FundingVertex L A I₀ Q T m → M → ℝ)
    (ρ : L → M → ℝ) (supply : Edge inc → M → ℝ) (e : Edge inc) : M → ℝ :=
  fundedOldPotential c G (.inr (.inl e)) + ρ e.val.1 * supply e

def scalar (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : L → M → ℝ) (supply : Edge inc → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ) :
    FullName (Name inc I₀) Q T → M → ℝ
  | .inl (.inr (.inl e)) => edgeScalar c G ρ supply e
  | i => rewrittenFundedScalar layout c G θ bank i

/-- On each fixed graph the supplementary field is the *whole*
rewritten scalar. Each moved edge has its own elementary coordinate. -/
def starFields (o : Option L) (c : Edge inc → ℝ) (G : FundingVertex L A I₀ Q T m → M → ℝ)
    (ρ : L → M → ℝ) (supply : Edge inc → M → ℝ) :
    FundingVertex (Kept o) A (I₀ ⊕ Moved inc o) Q T m → M → ℝ
  | .inl (.inl l) => G (.inl (.inl l.val))
  | .inl (.inr (.inl a)) => G (.inl (.inr (.inl a)))
  | .inl (.inr (.inr (.inl (.inl i)))) => G (.inl (.inr (.inr (.inl i))))
  | .inl (.inr (.inr (.inl (.inr e)))) => edgeScalar c G ρ supply e.val
  | .inl (.inr (.inr (.inr z))) => G (.inl (.inr (.inr (.inr z))))
  | .inr z => G (.inr z)

def originalFields (G : FundingVertex L A I₀ Q T m → M → ℝ) : L ⊕ A → M → ℝ :=
  Sum.elim (fun l => G (.inl (.inl l))) (fun a => G (.inl (.inr (.inl a))))

def pointShift (c : Edge inc → ℝ) (l : L) (a : A) := inverseShifts (O := Empty) c l (.inl a)

private theorem inverse_kept (c : Edge inc → ℝ) (o : Option L) (l : Kept o) (a : A) {Z : Type*} :
    inverseShifts (O := Z) (keptScale c o) l (.inl a) = pointShift c l.val a := by
  by_cases h : inc l.val a <;> simp [inverseShifts,pointShift,KeptInc,keptScale,wholeEdge,h]

theorem pointShift_noRectangle (c : Edge inc → ℝ)
    (hgraph : ∀ {i j a b}, i ≠ j → a ≠ b → inc i a → inc i b → inc j a → inc j b → False) :
    NoRectangle (pointShift c) := by
  intro i j a b hij hab hia hib hja hjb
  exact noRectangle_inverseShifts (O := Empty) c hgraph hij
    (fun eq => hab (Sum.inl.inj eq)) hia hib hja hjb

/-- Select exactly one active old line, including the pattern in which
none is active. The closed-support separation implies that every other
old-edge intervention has a vanishing first jet. -/
def activeLine (ρ : L → M → ℝ) (x : M) : Option L :=
  if h : ∃ l, 0 < ρ l x then some h.choose else none

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem kept_zero {r : L → A → ℝ} {G : L ⊕ A → M → ℝ} {ρ sf : L → M → ℝ}
    (p : MaterialFlagProgram (I := I) r G ρ sf) (x : M) (l : Kept (activeLine ρ x)) : ρ l.val x = 0 := by
  have hne := l.property
  by_cases h : ∃ k, 0 < ρ k x
  · have diff : some l.val ≠ some h.choose := by simpa only [activeLine,dif_pos h] using hne
    exact p.other_zero h.choose_spec (fun e => diff (congrArg some e))
  · exact le_antisymm (le_of_not_gt (fun hp => h ⟨l.val,hp⟩)) ((p.range l.val ⟨x,rfl⟩).1)

private theorem edgeBase_smooth (c : Edge inc → ℝ) (G : FundingVertex L A I₀ Q T m → M → ℝ)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (e : Edge inc) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fundedOldPotential c G (.inr (.inl e))) := by
  have hc : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M => c e) := contMDiff_const
  exact (hG _).sub (hc.mul (hG _))

theorem starFields_smooth (o : Option L) (c : Edge inc → ℝ) (G : FundingVertex L A I₀ Q T m → M → ℝ)
    (ρ : L → M → ℝ) (supply : Edge inc → M → ℝ) (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i))
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hs : ∀ e, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply e)) :
    ∀ v, ContMDiff I 𝓘(ℝ,ℝ) ∞ (starFields o c G ρ supply v) := by
  rintro ((l | (a | ((i | e) | z))) | v)
  · exact hG _
  · exact hG _
  · exact hG _
  · exact (edgeBase_smooth c G hG e.val).add ((hρ e.val.val.1).mul (hs e.val))
  · exact hG _
  · exact hG _

/-- At the material point the globally smooth scalar and the scalar
built from the one selected finite graph have equal true differentials. -/
theorem scalar_first_on_graph_of_cutoffs (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : L → M → ℝ) (supply : Edge inc → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hn : ∀ l y, 0 ≤ ρ l y)
    (hd : ∀ l k, l ≠ k → Disjoint (tsupport (ρ l)) (tsupport (ρ k)))
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (hs : ∀ e, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply e))
    (x : M) (name : FullName (Name inc I₀) Q T) :
    let o := activeLine ρ x
    intrinsicScalarFirst (I := I) (scalar layout c G ρ supply θ bank name) x =
      intrinsicScalarFirst (I := I) (rewrittenFundedScalar layout (keptScale c o)
        (starFields o c G ρ supply) θ bank (fullEquiv o name)) x := by
  intro o
  rcases name with (a | (e | i)) | z
  · rfl
  · by_cases h : some e.val.1 = o
    · rw [fullEquiv_edge,dif_pos h] <;> rfl
    · let l : Kept (activeLine ρ x) := ⟨e.val.1,h⟩
      have hz : ρ l.val x = 0 := by
        by_cases hex : ∃ j, 0 < ρ j x
        · have hne : l.val ≠ hex.choose := by
            intro eq
            apply l.property
            simpa only [activeLine,dif_pos hex] using congrArg some eq
          by_contra hbad
          exact Set.disjoint_left.mp (hd _ _ hne) (subset_tsupport _ hbad)
            (subset_tsupport _ hex.choose_spec.ne')
        · exact le_antisymm (le_of_not_gt (fun h => hex ⟨l.val,h⟩)) (hn _ _)
      have hjet := (cutoff_rewrite_first_jet_at_zero ((edgeBase_smooth c G hG e).mdifferentiableAt (by simp))
        ((hρ e.val.1).mdifferentiableAt (by simp)) ((hs e).mdifferentiableAt (by simp))
        (hn e.val.1) hz).2
      rw [fullEquiv_edge,dif_neg h]
      exact congrArg ContinuousLinearMap.toLinearMap hjet
  · rfl
  · rfl

/-- The elected flag program supplies the geometric cutoff properties. -/
theorem scalar_first_on_graph (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ sf : L → M → ℝ) (supply : Edge inc → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ)
    (p : MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (hs : ∀ e, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply e))
    (x : M) (name : FullName (Name inc I₀) Q T) :
    let o := activeLine ρ x
    intrinsicScalarFirst (I := I) (scalar layout c G ρ supply θ bank name) x =
      intrinsicScalarFirst (I := I) (rewrittenFundedScalar layout (keptScale c o)
        (starFields o c G ρ supply) θ bank (fullEquiv o name)) x :=
  scalar_first_on_graph_of_cutoffs layout c G ρ supply θ bank p.smooth
    (fun l x => (p.range l ⟨x,rfl⟩).1) p.disjoint hG hs x name

/-- The edge renaming preserves all true square relations in the very
same held positions. The new matrix uses the actual material firsts
both at the line interventions and at the paid-bank interventions. -/
theorem scalar_square_relation (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ sf : L → M → ℝ) (supply : Edge inc → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ)
    (p : MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (hs : ∀ e, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply e))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hb : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a j))
    (hn : ∀ a y, 0 ≤ θ a y) (name : Fin q ≃ FullName (Name inc I₀) Q T) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (w : Fin q → ℝ) :
    let o := activeLine ρ x
    let S := starFields o c G ρ supply
    let fields := rewrittenFundedFields layout S θ bank
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (fields j) x)
    let B := SharpBaseline.fundedSquares layout (fun a => θ a x = 0) (keptScale c o) (name.trans (fullEquiv o))
    (∑ i, w i • intrinsicScalarSquare (I := I) (scalar layout c G ρ supply θ bank (name i)) x) = 0 ↔
      combination (actualRows P B) w = 0 := by
  intro o S fields P B
  have eqn (i : Fin q) :
      intrinsicScalarSquare (I := I) (scalar layout c G ρ supply θ bank (name i)) x =
      intrinsicScalarSquare (I := I) (rewrittenFundedScalar layout (keptScale c o) S θ bank
        ((name.trans (fullEquiv o)) i)) x := by
    exact congrArg (fun α : TangentSpace I x →ₗ[ℝ] ℝ => α.smulRight α)
      (scalar_first_on_graph layout c G ρ sf supply θ bank p hG hs x (name i))
  simp only [eqn]
  exact rewrittenFundedScalar_relation layout (keptScale c o) S θ bank
    (starFields_smooth o c G ρ supply hG p.smooth hs) hθ hb hn (name.trans (fullEquiv o)) x b w

private theorem reading_on_kept {Z : Type*} (c : Edge inc → ℝ) (o : Option L)
    (P : Matrix (Fin n) (L ⊕ A) ℝ) (D : Matrix (Fin n) (Kept o ⊕ (A ⊕ Z)) ℝ)
    (hl : ∀ i l, D i (.inl l) = P i (.inl l.val)) (ha : ∀ i a, D i (.inr (.inl a)) = P i (.inr a))
    (j : FlagLabel (Kept o) (A ⊕ Z)) (hj : Issued (inverseShifts (keptScale c o)) j) :
    ∃ u : FlagLabel L A, u.1 = j.1.val ∧ Issued (pointShift c) u ∧
      flagReading (inverseShifts (keptScale c o)) j D = flagReading (pointShift c) u P := by
  rcases j with ⟨l, _ | ⟨center,a,b⟩⟩
  · exact ⟨(l.val,none),rfl,trivial,funext fun i => hl i l⟩
  · rcases hj with ⟨hab, hla, hlb⟩
    rcases a with a | a
    · rcases b with b | b
      · refine ⟨(l.val,some (center,a,b)),rfl,⟨fun e => hab (congrArg Sum.inl e),?_,?_⟩,?_⟩
        · simpa only [inverse_kept] using hla
        · simpa only [inverse_kept] using hlb
        · funext i
          simp only [flagReading,hl,ha,inverse_kept]
      · exact (hlb rfl).elim
    · exact (hla rfl).elim

/-- The actual old-kernel test on the entire funded table, with all moved
edges, original isolates, and the banks' fallbacks in their correct slots.
The only line coordinates used in issued readings are the retained ones. -/
theorem issued_on_funded_table (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ sf : L → M → ℝ) (supply : Edge inc → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ)
    (p : MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    let o := activeLine ρ x
    let S := starFields o c G ρ supply
    let fields := rewrittenFundedFields layout S θ bank
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (fields j) x)
    let r := inverseShifts (O := OldIsolates (I₀ ⊕ Moved inc o) Q T) (keptScale c o)
    ∀ j, Issued r j → flagReading r j (P.submatrix id Sum.inl) ≠ 0 := by
  intro o S fields P r j hj hz
  let P₀ := basisFirstMatrix b (fun i => intrinsicScalarFirst (I := I) (originalFields G i) x)
  obtain ⟨u,hu,hi,he⟩ := reading_on_kept c o P₀ (P.submatrix id Sum.inl) (fun _ _ => rfl) (fun _ _ => rfl) j hj
  have hzero := (flagReading_basis_eq_zero_iff b _ (pointShift c) u).mp (he.symm.trans hz)
  have onPlateau : x ∈ {y : M | ρ u.1 y = 1} := interior_subset (p.critical_plateau x u hi hzero)
  have hone : ρ u.1 x = 1 := onPlateau
  rw [hu,kept_zero p x j.1] at hone
  exact zero_ne_one hone

/-- The third test of the funded-baseline classification is supplied on
the material graph. The sparse rank, support union, and enabled-bank
conditions below are evaluated on this same graph and material matrix. -/
theorem scalar_corank_of_three_tests (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (hc : ∀ e, c e ≠ 0)
    (hgraph : ∀ {i j a b}, i ≠ j → a ≠ b → inc i a → inc i b → inc j a → inc j b → False)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ sf : L → M → ℝ) (supply : Edge inc → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ)
    (p : MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (hs : ∀ e, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply e))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hb : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a j))
    (hn : ∀ a y, 0 ≤ θ a y) (name : Fin q ≃ FullName (Name inc I₀) Q T) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    let o := activeLine ρ x
    let enabled a := θ a x = 0
    let S := starFields o c G ρ supply
    let fields := rewrittenFundedFields layout S θ bank
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (fields j) x)
    let B := SharpBaseline.fundedSquares layout enabled (keptScale c o) (name.trans (fullEquiv o))
    let actual := actualRows P B
    let support := fun w => columnSet (combination B w)
    (∀ w, combination actual w = 0 → (combination B w).rank ≤ 2) →
    (∀ w v, combination actual w = 0 → combination actual v = 0 → w ≠ 0 → v ≠ 0 →
      Module.finrank ℝ (Funded.supportedFirstKernel P (support w ∪ support v)) ≤ 1) →
    (∀ w, combination actual w = 0 → w ≠ 0 → ∀ a, enabled a →
      LinearIndependent ℝ (fun i : {j // j ∈ support w ∩ {k | tag k = some a}} => P.col i.val)) →
    Module.finrank ℝ (Fintype.linearCombination ℝ
      (fun i => intrinsicScalarSquare (I := I) (scalar layout c G ρ supply θ bank (name i)) x)).ker ≤ 1 := by
  intro o enabled S fields P B actual support hr hu hbanks
  have he : (Fintype.linearCombination ℝ
      (fun i => intrinsicScalarSquare (I := I) (scalar layout c G ρ supply θ bank (name i)) x)).ker =
      (combinationLinearMap actual).ker := by
    ext w
    simp only [LinearMap.mem_ker,Fintype.linearCombination_apply]
    change _ ↔ combination (actualRows P B) w = 0
    simpa only [o,enabled,S,fields,P,B] using
      scalar_square_relation layout c G ρ sf supply θ bank p hG hs hθ hb hn name x b w
  rw [he]
  have hsub : ∀ {i j : Kept o} {a b : A}, i ≠ j → a ≠ b → KeptInc inc o i a → KeptInc inc o i b →
      KeptInc inc o j a → KeptInc inc o j b → False := by
    intro i j a b hij hab hia hib hja hjb
    exact hgraph (fun h => hij (Subtype.ext h)) hab hia hib hja hjb
  exact funded_baseline_corank layout enabled (keptScale c o) (fun e => hc (wholeEdge o e))
    hsub (name.trans (fullEquiv o)) P hr hu
    (fun u hf hz => ((no_flag_in_first_kernel_iff _ _).mpr
      (issued_on_funded_table layout c G ρ sf supply θ bank p x b)) u hz hf) hbanks

abbrev SupplyName (inc : L → A → Prop) (Q T : Type*) := Edge inc ⊕ (Fin 2 × PaidName Q T)

def supplyRow : SupplyName inc Q T → FullName (Name inc I₀) Q T :=
  Sum.elim (fun e => .inl (.inr (.inl e))) Sum.inr

/-- All positive old-edge and bank interventions take their independent
first perturbations from one finite affine jet array. The same parameter
preserves every physical scalar value at this mark. -/
theorem simultaneous_supply_lifts (atlas : FiniteJetAtlas I M) (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (c : Edge inc → ℝ) (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : L → M → ℝ)
    (supply : Edge inc → M → ℝ) (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (hs : ∀ e, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply e))
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (hb : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a j))
    (x : M) (J : SupplyName inc Q T → TangentSpace I x →L[ℝ] ℝ) :
    let cutoff : SupplyName inc Q T → M → ℝ := Sum.elim (fun e => ρ e.val.1) (fun z => θ z.1)
    let F := scalar layout c G ρ supply θ bank
    ∃ v : FiniteJetParameters atlas (SupplyName inc Q T),
      let F' := scalar layout c G ρ (fun e => supply e + finiteJetField atlas v (.inl e)) θ
        (fun a j => bank a j + finiteJetField atlas v (.inr (a,j)))
      (∀ i, F' i x = F i x) ∧ ∀ i, mvfderiv I (F' (supplyRow i)) x =
        mvfderiv I (F (supplyRow i)) x + (if cutoff i x = 0 then 0 else J i) := by
  intro cutoff F
  let slope i := (cutoff i x)⁻¹ • J i
  obtain ⟨v,hv⟩ := finiteJetField_realizes_firstJets atlas x (fun _ => 0) slope
  let base : SupplyName inc Q T → M → ℝ :=
    Sum.elim (fun e => fundedOldPotential c G (.inr (.inl e))) (fun z => fundedPaidPotential layout G z.1 z.2)
  let S : SupplyName inc Q T → M → ℝ := Sum.elim supply (fun z => bank z.1 z.2)
  have hbase : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (base i) := by
    rintro (e | ⟨a,j⟩)
    · exact edgeBase_smooth c G hG e
    · exact linearMaterialPotential_smooth _ _ (fun u => hG (.inr (a,u)))
  have hcut : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (cutoff i) := by
    rintro (e | ⟨a,j⟩)
    · exact hρ _
    · exact hθ _
  have hS : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (S i) := by
    rintro (e | ⟨a,j⟩)
    · exact hs _
    · exact hb _ _
  have eqv (i : SupplyName inc Q T) := cutoff_rewrite_first_jet_variation
    ((hbase i).mdifferentiableAt (by simp)) ((hcut i).mdifferentiableAt (by simp))
    ((hS i).mdifferentiableAt (by simp)) ((finiteJetField_contMDiff atlas v i).mdifferentiableAt (by simp))
    (hv i).1
  refine ⟨v,?_,?_⟩
  · rintro ((a | (e | i)) | z)
    · rfl
    · exact (eqv (.inl e)).1
    · rfl
    · exact (eqv (.inr z)).1
  · intro i
    have hd := (eqv i).2
    rw [(hv i).2] at hd
    have hslope : cutoff i x • slope i = if cutoff i x = 0 then 0 else J i := by
      by_cases hz : cutoff i x = 0 <;> simp [hz,slope,smul_smul]
    rw [hslope] at hd
    cases i <;> exact hd

#print axioms simultaneous_supply_lifts
#print axioms scalar_square_relation
#print axioms issued_on_funded_table
#print axioms scalar_corank_of_three_tests

end CriticalEmbedding.Coefficients.FlagStarRows
