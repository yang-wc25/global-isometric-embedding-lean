import CriticalEmbedding.Coefficients.RewrittenRowBudget
import CriticalEmbedding.Coefficients.RewrittenIntegerWindow

/-! The effective sample is read from one affine field on the original
numeric register and both supplementary old/paid families. Its activated
firsts are derivatives of the globally rewritten scalar, including the
derivative of the cutoff. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {A L I₀ Q T V U D M E H : Type*} [Fintype A] [Fintype L] [Fintype I₀] [Fintype Q] [Fintype T]
  [Fintype D] [Fintype V] [Fintype U] {inc : L → A → Prop} [Fintype (Edge inc)] {q n s v p m : ℕ}

/-- The old sparse-window reader retains its own fallback slots. The
additional edge and paid supplies are distinct coordinates of the same
scalar tuple. -/
def baseNameInclusion :
    RegisteredInputs V V U (A ⊕ I₀) ↪ RegisteredInputs V V U (A ⊕ OldIsolates I₀ Q T) :=
  (Equiv.refl V).toEmbedding.sumMap ((Equiv.refl V).toEmbedding.sumMap
    ((Equiv.refl U).toEmbedding.sumMap ((Equiv.refl A).toEmbedding.sumMap Function.Embedding.inl)))

def materialInputOrder :
    RegisteredInputs V V U (A ⊕ OldIsolates (I₀ ⊕ Edge inc) Q T) ↪
      RegisteredInputs V V U (A ⊕ OldIsolates I₀ Q T) ⊕ SupplyName inc Q T :=
  (supplyRawOrder inc).symm.toEmbedding.trans (baseNameInclusion.sumMap (Equiv.refl _).toEmbedding)

theorem contDiff_characterReadingMatrix {J B : Type*} [Fintype J] [Fintype B]
    (i : RegisteredNames (CharacterLine n) B B J) (j : RegisteredInputs V V U J) :
    ContDiff ℝ ∞ (fun w : CharacterNumbers n U V B => characterReadingMatrix w i j) := by
  rcases i with i | (i | (i | i)) <;> rcases j with j | (j | (j | j)) <;>
    simp only [characterReadingMatrix,registerCoefficientMatrix,Sum.elim_inl,Sum.elim_inr] <;>
      first | exact contDiff_const | exact contDiff_apply ℝ _ _

def slotCutoff (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ) : SupplyName inc Q T → M → ℝ :=
  Sum.elim (fun e => ρ e.val.1) (fun z => θ z.1)

def activeSupply (o : Option L) (disabled : Fin 2 → Prop) : SupplyName inc Q T → Prop :=
  Sum.elim (fun e => some e.val.1 = o) (fun z => disabled z.1)

/-- Fixed smooth scalar potentials at a fixed program and pattern. The
preselected pattern agrees with a given physical point whenever its
activated cutoffs there are positive. -/
def effectiveAtoms (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : FundingVertex L A I₀ Q T m → D → ℝ) (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ)
    (act : SupplyName inc Q T → Prop) (raw : D ⊕ SupplyName inc Q T → M → ℝ) :
    D ⊕ SupplyName inc Q T → M → ℝ :=
  let G i := linearMaterialPotential (g i) (fun j => raw (.inl j))
  let F := scalar layout c G ρ (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j))))
  Sum.elim (fun i => raw (.inl i)) (fun s => if act s then F (supplyRow s) else raw (.inr s))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem activeSupply_at (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ) (hθ : ∀ a x, 0 ≤ θ a x)
    (center x : M) (hx : x ∈ (extChartAt I center).source) :
    extChartAt I center x ∈
      rewriteOpen (I := I) center (activeSupply (inc := inc) (Q := Q) (T := T) (activeLine ρ x) (fun a => θ a x ≠ 0))
        (slotCutoff ρ θ) := by
  refine ⟨(extChartAt I center).map_source hx,mem_iInter.mpr ?_⟩
  rintro ⟨e | z,hs⟩
  · change 0 < ρ e.val.1 ((extChartAt I center).symm (extChartAt I center x))
    rw [(extChartAt I center).left_inv hx]
    change some e.val.1 = activeLine ρ x at hs
    by_cases h : ∃ l, 0 < ρ l x
    · rw [activeLine,dif_pos h] at hs
      rw [Option.some.inj hs]
      exact h.choose_spec
    · simp [activeLine,h] at hs
  · change 0 < θ z.1 ((extChartAt I center).symm (extChartAt I center x))
    rw [(extChartAt I center).left_inv hx]
    exact lt_of_le_of_ne (hθ z.1 x) (Ne.symm hs)

theorem effectiveAtoms_smooth (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : FundingVertex L A I₀ Q T m → D → ℝ) (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ)
    (act : SupplyName inc Q T → Prop) (raw : D ⊕ SupplyName inc Q T → M → ℝ)
    (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j)) (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (j : D ⊕ SupplyName inc Q T) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (effectiveAtoms layout c g ρ θ act raw j) := by
  rcases j with d | s
  · exact hr _
  by_cases hs : act s
  · simp only [effectiveAtoms,Sum.elim_inr,if_pos hs]
    let G (i : FundingVertex L A I₀ Q T m) := linearMaterialPotential (g i) (fun j => raw (.inl j))
    have hG (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hr (.inl j))
    rcases s with e | ⟨a,j⟩
    · have hc : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M => c e) := contMDiff_const
      exact ((hG _).sub (hc.mul (hG _))).add ((hρ _).mul (hr _))
    · exact (linearMaterialPotential_smooth _ _ (fun v => hG (.inr (a,v)))).add ((hθ _).mul (hr _))
  · simpa only [effectiveAtoms,Sum.elim_inr,if_neg hs] using hr (.inr s)

theorem effectiveAtoms_chart_first (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ SupplyName inc Q T))
    (f₀ : D ⊕ SupplyName inc Q T → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : FundingVertex L A I₀ Q T m → D → ℝ) (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (act : SupplyName inc Q T → Prop) (center : M) (t : Fin p → ℝ) (y : E)
    (hy : y ∈ (extChartAt I center).target) (i : D ⊕ SupplyName inc Q T) :
    let raw := affineGlobalField atlas f₀ (coords t)
    let F := effectiveAtoms layout c g ρ θ act raw
    (affineRewriteRaw (I := I) (W := Fin 0 → ℝ) (D := D) (S := SupplyName inc Q T) atlas
      (fixedCoords (P := FiniteJetParameters atlas (D ⊕ SupplyName inc Q T)) coords) f₀ center act
      (slotBase (I₀ := I₀) (D := D) (E := E) layout c (fun _ : Fin 0 → ℝ => g)) (slotCutoff ρ θ) (t,y)).2 i = fderiv ℝ (F i ∘ (extChartAt I center).symm) y := by
  intro raw F
  rcases i with d | s
  · rfl
  · by_cases hs : act s
    · have param : ((fixedCoords (P := FiniteJetParameters atlas (D ⊕ SupplyName inc Q T)) coords) t).2=coords t := rfl
      simpa only [F,raw,effectiveAtoms,slotCutoff,Sum.elim_inr,if_pos hs,param] using!
        affineRewriteRaw_active_first (I := I) (D := D) (W := Fin 0 → ℝ) (I₀ := I₀) atlas
          (fixedCoords (P := FiniteJetParameters atlas (D ⊕ SupplyName inc Q T)) coords) f₀ hf layout c
          (fun _ : Fin 0 → ℝ => g) ρ θ hρ hθ act s hs center t y hy
    · simp only [F,effectiveAtoms,Sum.elim_inr,if_neg hs,affineRewriteRaw,rewriteRead,affineGlobalChartJets] <;> rfl

/-- The auxiliary first reader, in any fixed numeric order, is exactly
the first of the explicit smooth potential belonging to each atom. -/
theorem fixedFirsts_material {P₁ P₂ R J : Type*} [Fintype P₁] [Fintype P₂] [Fintype R] [Fintype J]
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ SupplyName inc Q T))
    (f₀ : D ⊕ SupplyName inc Q T → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : FundingVertex L A I₀ Q T m → D → ℝ) (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (act : SupplyName inc Q T → Prop) (center : M) (t : Fin p → ℝ) (x : M) (hx : x ∈ (extChartAt I center).source)
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs P₁ P₂ R J ↪ D ⊕ SupplyName inc Q T) :
    let raw := affineGlobalField atlas f₀ (coords t)
    let F := effectiveAtoms layout c g ρ θ act raw
    let read := fixedFirsts atlas coords f₀ center act (slotBase layout c (fun _ : ℝ => g) 0) (slotCutoff ρ θ) b names
    ∀ k i, read (t,extChartAt I center x) i k = intrinsicScalarFirst (I := I) (F (names i)) x (materialChartBasis b hx k) := by
  intro raw F read k i
  have hraw j : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j) := (hf j).add (finiteJetField_contMDiff atlas (coords t) j)
  have h := effectiveAtoms_chart_first atlas coords f₀ hf layout c g ρ θ hρ hθ act center t _
    ((extChartAt I center).map_source hx) (names i)
  exact (DFunLike.congr_fun h (b k)).trans
    (materialChartBasis_first b hx (F (names i)) (effectiveAtoms_smooth layout c g ρ θ act raw hraw hρ hθ _) k).symm

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

abbrev Original (n : ℕ) (I₀ V U : Type*) := RawNames n I₀ V V U
abbrev Supplies (pos : 0 < n) := SupplyName (oldIncidence pos) (Quints n) (Triples n)

def physicalWeights (w : CharacterNumbers n U V (Bank n)) (i : PhysicalVertices n I₀) :
    Original n I₀ V U → ℝ := characterReadingMatrix w (channel i)

theorem physicalWeights_smooth (i : PhysicalVertices n I₀) (j : Original n I₀ V U) :
    ContDiff ℝ ∞ (fun w : CharacterNumbers n U V (Bank n) => physicalWeights w i j) :=
  contDiff_characterReadingMatrix _ _

/-- Every column of the registered sparse-frame matrix is the material
first of the very same effective field, with the affine tuple, original
numeric coefficients, original old fallback, and extra arrays fixed. -/
theorem physical_effective_table (pos : 0 < n)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (w : CharacterNumbers n U V (Bank n)) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (act : Supplies pos → Prop) (center : M) (t : Fin p → ℝ) (x : M) (hx : x ∈ (extChartAt I center).source)
    (b : Module.Basis (Fin n) ℝ E) (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos))) :
    let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
    let raw := affineGlobalField atlas f₀ (coords t)
    let F := effectiveAtoms layout c (physicalWeights w) ρ θ act raw
    let read := fixedFirsts atlas coords f₀ center act (slotBase layout c physicalWeights w) (slotCutoff ρ θ) b names
    let fields := characterPhysicalFields w (fun j => F (names j))
    realSparseMaterialColumns (e.trans channel) w (read (t,extChartAt I center x)) =
      (basisFirstMatrix (materialChartBasis b hx) (fun j => intrinsicScalarFirst (I := I) (fields j) x)).submatrix id e := by
  intro names raw F read fields
  have hraw j : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j) := (hf j).add (finiteJetField_contMDiff atlas (coords t) j)
  have hF i := effectiveAtoms_smooth layout c (physicalWeights w) ρ θ act raw hraw hρ hθ (names i)
  have hid := fixedFirsts_material atlas coords f₀ hf layout c (physicalWeights w) ρ θ hρ hθ act center t x hx b names
  let J := Free n (I₀ ⊕ Edge (oldIncidence pos))
  let α : RegisteredInputs V V U J → Fin n → ℝ := read (t,extChartAt I center x)
  let weights : Matrix (RegisteredNames (CharacterLine n) (Bank n) (Bank n) J) (RegisteredInputs V V U J) ℝ :=
    characterReadingMatrix (J := J) w
  have eq := registerCoefficientMatrix_mul (n := n) (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j))))
    (fun i j => w (.inr (.inr (.inl (i,j))))) (fun i j => w (.inr (.inr (.inr (.inl (i,j))))))
    (fun i j => w (.inr (.inr (.inr (.inr (i,j)))))) α
  have sample := registeredSampleMap_apply
    (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j))))
    (fun i j => w (.inr (.inr (.inl (i,j))))) (fun i j => w (.inr (.inr (.inr (.inl (i,j))))))
    (fun i j => w (.inr (.inr (.inr (.inr (i,j)))))) α
  ext k j
  have he := (congrFun (congrFun eq (channel (e j))) k).symm
  refine (congrFun (congrFun sample (channel (e j))) k).trans (he.trans ?_)
  have hf₁ := linearMaterialPotential_first (I := I) (characterReadingMatrix w (channel (e j))) (fun i => F (names i)) hF x
  change (weights * (Matrix.of α : Matrix (RegisteredInputs V V U J) (Fin n) ℝ)) (channel (e j)) k =
    intrinsicScalarFirst (I := I) (linearMaterialPotential (characterReadingMatrix w (channel (e j))) (fun i => F (names i))) x (materialChartBasis b hx k)
  rw [hf₁]
  simp only [weights,Matrix.mul_apply,Matrix.of_apply,linearMaterialFirst,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z => characterReadingMatrix w (channel (e j)) i * z) (hid k i)

#print axioms activeSupply_at
#print axioms physical_effective_table

end CriticalEmbedding.Coefficients.FlagStarRows
