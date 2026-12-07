import CriticalEmbedding.Coefficients.FundedScalarWindow
import CriticalEmbedding.Incidence.BoundaryConsistency

/-! The two smooth fallback additions on the actual scalar functions.
The pointwise funded table uses the unmodified master register on the
zero set and the genuine rewritten scalar as its own isolate on the
positive set. The test never differentiates a switching predicate. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Matrix Bundle Manifold Filter Incidence Incidence.OldClassification Incidence.OldRows
  Incidence.BaselineBlocks Incidence.MasterGroup Incidence.FundedBaseline Continuation
open scoped Classical BigOperators ContDiff Topology

variable {E H M L A I₀ Q T : Type*} [Fintype L] [Fintype A] [Fintype I₀] [Fintype Q] [Fintype T]
  {inc : L → A → Prop} [Fintype (Edge inc)] {m n q : ℕ}

abbrev FundingVertex (L A I₀ Q T : Type*) (m : ℕ) :=
  FullVertex (OldVertices L A I₀ Q T) (Fin (m+12)) Q T

/-- The original old point, edge and isolate potentials. -/
def fundedOldPotential (c : Edge inc → ℝ) (G : FundingVertex L A I₀ Q T m → M → ℝ) :
    Name inc I₀ → M → ℝ
  | .inl a => G (.inl (.inr (.inl a)))
  | .inr (.inl j) => G (.inl (.inl j.val.1)) - c j • G (.inl (.inr (.inl j.val.2)))
  | .inr (.inr i) => G (.inl (.inr (.inr (.inl i))))

/-- A paid scalar before the additive alteration. The two copies and
all their private and public positions retain their original names. -/
def fundedPaidPotential (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (a : Fin 2) (j : PaidName Q T) : M → ℝ :=
  linearMaterialPotential (paidFirst (layout a) j) (fun v => G (.inr (a,v)))

def rewrittenFundedScalar (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : Fin 2 → M → ℝ)
    (supply : Fin 2 → PaidName Q T → M → ℝ) : FullName (Name inc I₀) Q T → M → ℝ
  | .inl o => fundedOldPotential c G o
  | .inr (a,j) => fundedPaidPotential layout G a j + ρ a * supply a j

/-- On a positive rewrite the formal fallback coordinate is the full
material scalar. The unused value of this coordinate at a zero of its
cutoff does not enter any enabled row. -/
def rewrittenFundedFields (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : Fin 2 → M → ℝ)
    (supply : Fin 2 → PaidName Q T → M → ℝ) :
    FundingVertex L A I₀ Q T m → M → ℝ
  | .inl (.inr (.inr (.inr (a,j)))) => fundedPaidPotential layout G a j + ρ a * supply a j
  | v => G v

theorem template_old_eq (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (G : FundingVertex L A I₀ Q T m → M → ℝ) (o : Name inc I₀) :
    linearMaterialPotential (tableFirst layout enabled (old c) (fallback c) (.inl o)) G = fundedOldPotential c G o := by
  funext x
  rcases o with a | (j | i)
  · simp [linearMaterialPotential,tableFirst,Fintype.sum_sum_type,old,oldReading,namedFirst,expandName,
      elementaryCoordinate,fundedOldPotential]
  · simp [linearMaterialPotential,tableFirst,Fintype.sum_sum_type,old,oldReading,namedFirst,expandName,
      elementaryCoordinate,fundedOldPotential,sub_mul,Finset.sum_sub_distrib]
  · simp [linearMaterialPotential,tableFirst,Fintype.sum_sum_type,old,oldReading,namedFirst,expandName,
      elementaryCoordinate,fundedOldPotential]

theorem template_enabled_eq (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (G : FundingVertex L A I₀ Q T m → M → ℝ) (a : Fin 2) (j : PaidName Q T) (ha : enabled a) :
    linearMaterialPotential (tableFirst layout enabled (old c) (fallback c) (.inr (a,j))) G =
      fundedPaidPotential layout G a j := by
  funext x
  simp [linearMaterialPotential,tableFirst,ha,Fintype.sum_sum_type,Fintype.sum_prod_type,
    fundedPaidPotential,ite_mul]

private theorem template_disabled_eq (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (G : FundingVertex L A I₀ Q T m → M → ℝ) (a : Fin 2) (j : PaidName Q T) (ha : ¬ enabled a) :
    linearMaterialPotential (tableFirst layout enabled (old c) (fallback c) (.inr (a,j))) G =
      G (.inl (.inr (.inr (.inr (a,j))))) := by
  funext x
  simp [linearMaterialPotential,tableFirst,ha,Fintype.sum_sum_type,fallback,oldReading,namedFirst,
    expandName,elementaryCoordinate]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem rewrittenFundedScalar_smooth (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : Fin 2 → M → ℝ)
    (supply : Fin 2 → PaidName Q T → M → ℝ) (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i))
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hS : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply a j)) :
    ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (rewrittenFundedScalar layout c G ρ supply i) := by
  rintro (o | ⟨a,j⟩)
  · rw [rewrittenFundedScalar,← template_old_eq layout (fun _ => True)]
    exact linearMaterialPotential_smooth _ G hG
  · exact (linearMaterialPotential_smooth _ _ (fun v => hG (.inr (a,v)))).add ((hρ a).mul (hS a j))

theorem rewrittenFundedFields_smooth (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : Fin 2 → M → ℝ)
    (supply : Fin 2 → PaidName Q T → M → ℝ) (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i))
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hS : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply a j)) :
    ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (rewrittenFundedFields layout G ρ supply i) := by
  rintro ((l | (p | (i | ⟨a,j⟩))) | v)
  · exact hG _
  · exact hG _
  · exact hG _
  · exact (linearMaterialPotential_smooth _ _ (fun v => hG (.inr (a,v)))).add ((hρ a).mul (hS a j))
  · exact hG _

/-- The literal derivative identity at every material point, including
arbitrary cutoff zero sets. The same global smooth scalar provides both
sides of the value at a positive fallback. -/
theorem rewrittenFundedScalar_first (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : Fin 2 → M → ℝ) (supply : Fin 2 → PaidName Q T → M → ℝ)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (hS : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply a j)) (hn : ∀ a x, 0 ≤ ρ a x) (x : M)
    (name : FullName (Name inc I₀) Q T) :
    let enabled a := ρ a x = 0
    let fields := rewrittenFundedFields layout G ρ supply
    intrinsicScalarFirst (I := I) (rewrittenFundedScalar layout c G ρ supply name) x =
      linearMaterialFirst (tableFirst layout enabled (old c) (fallback c) name)
        (fun j => intrinsicScalarFirst (I := I) (fields j) x) := by
  intro enabled fields
  rw [← linearMaterialPotential_first _ fields (rewrittenFundedFields_smooth layout G ρ supply hG hρ hS)]
  rcases name with o | ⟨a,j⟩
  · rw [template_old_eq]
    rcases o with p | (e | i) <;> rfl
  · by_cases h : enabled a
    · rw [template_enabled_eq layout enabled c fields a j h]
      have hφ : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fundedPaidPotential layout G a j) :=
        linearMaterialPotential_smooth _ _ (fun v => hG (.inr (a,v)))
      have hj := (cutoff_rewrite_first_jet_at_zero (hφ.mdifferentiableAt (by simp))
        ((hρ a).mdifferentiableAt (by simp)) ((hS a j).mdifferentiableAt (by simp)) (hn a) h).2
      exact congrArg ContinuousLinearMap.toLinearMap hj
    · rw [template_disabled_eq layout enabled c fields a j h]
      rfl

/-- The funded matrix for the exact zero pattern detects every true
linear relation among the globally rewritten physical squares. -/
theorem rewrittenFundedScalar_relation (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : Fin 2 → M → ℝ) (supply : Fin 2 → PaidName Q T → M → ℝ)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (hS : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply a j)) (hn : ∀ a x, 0 ≤ ρ a x)
    (name : Fin q ≃ FullName (Name inc I₀) Q T) (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (w : Fin q → ℝ) :
    let fields := rewrittenFundedFields layout G ρ supply
    let enabled a := ρ a x = 0
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (fields j) x)
    let B := SharpBaseline.fundedSquares layout enabled c name
    (∑ i, w i • intrinsicScalarSquare (I := I) (rewrittenFundedScalar layout c G ρ supply (name i)) x) = 0 ↔
      combination (actualRows P B) w = 0 := by
  intro fields enabled P B
  let r := fun i => tableFirst layout enabled (old c) (fallback c) (name i)
  let α := fun j => intrinsicScalarFirst (I := I) (fields j) x
  let a := fun i => linearMaterialFirst (r i) α
  have row (i : Fin q) :
      intrinsicScalarSquare (I := I) (rewrittenFundedScalar layout c G ρ supply (name i)) x=(a i).smulRight (a i) := by
    have hd : intrinsicScalarFirst (I := I) (rewrittenFundedScalar layout c G ρ supply (name i)) x=a i :=
      rewrittenFundedScalar_first layout c G ρ supply hG hρ hS hn x (name i)
    exact congrArg (fun f : TangentSpace I x →ₗ[ℝ] ℝ => f.smulRight f) hd
  have eqsum : (∑ i, w i • intrinsicScalarSquare (I := I) (rewrittenFundedScalar layout c G ρ supply (name i)) x) =
      ∑ i, w i • (a i).smulRight (a i) :=
    Finset.sum_congr rfl (fun i _ => congrArg (fun v => w i • v) (row i))
  rw [eqsum]
  exact (actualRows_kernel_iff_intrinsic b α r w).symm

#print axioms rewrittenFundedScalar_first
#print axioms rewrittenFundedScalar_relation
end CriticalEmbedding.Coefficients
