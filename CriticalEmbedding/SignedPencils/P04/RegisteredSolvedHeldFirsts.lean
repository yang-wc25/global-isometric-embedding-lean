import CriticalEmbedding.SignedPencils.P04.RegisteredMaterialChartFields

/-! # The original solved scalar in each registered held position

The ordinary observations and the last pulse use the same solved
measuring family at the chosen D coupling. Taking their chart firsts
as columns reproduces the registered scalar reading at every position.
The original funded window supplies their common smoothness radius.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Bundle Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {pos : 0<n} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hpos : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hpos)) :=
  Fintype.ofFinite _

def registeredSolvedRecipe {X : Type*} {m k : ℕ} (base : Recipe X m k)
    (field : X → Fin (m+1) → ℝ) : Recipe X m k :=
  {base with phase := fun i x => field x i.castSucc, pulsePhase := fun x => field x (Fin.last m)}

/-- On the actual coupled field the ordinary recipe is the named C45
recipe; the same solved field at the last named slot fills the pulse. -/
theorem registeredSolvedRecipe_eq_named {X Site Color : Type*} [Fintype Site] {m k : ℕ}
    (base : Recipe X m k) (layout : MeasuringLayout Site Color (Fin (m+1)))
    (sw : Site → X → ℝ) (old : X → Fin (m+1) → ℝ) (ε : ℝ) :
    let g := solvedScalarFamily layout sw old ε
    registeredSolvedRecipe base g =
      namedCoupledOrdinaryRecipe {base with pulsePhase := fun x => g x (Fin.last m)}
        Fin.castSucc layout sw old ε := rfl

/-- The columns are the first derivatives of the original scalar
fields in the fixed registered primal basis. -/
def registeredSolvedSlotMatrix {m : ℕ} (b : Basis (Fin n) ℝ (Eu n))
    (g : Fin m → Eu n → ℝ) (x : Eu n) : Matrix (Fin n) (Fin m) ℝ :=
  fun a i => fderiv ℝ (g i) x (b a)

theorem registered_solved_column_first {m : ℕ} (b : Basis (Fin n) ℝ (Eu n))
    (g : Fin m → Eu n → ℝ) (x : Eu n) (i : Fin m) :
    (terminalCovectorBasis b).equivFun.symm ((registeredSolvedSlotMatrix b g x).mulVec (Pi.single i 1)) =
      fderiv ℝ (g i) x := by
  apply (terminalCovectorBasis b).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext a
  simp [registeredSolvedSlotMatrix,Matrix.mulVec,dotProduct,Pi.single_apply,terminalCovectorBasis_apply]

/-- The installed frame and the registered ordinary selectors use the
same name; the last position differentiates the actual recipe pulse. -/
theorem registered_solved_recipe_first {X : Type*} {m k q p rest : ℕ}
    (base : Recipe X m k) (field : X → Fin (m+1) → ℝ)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest)) (χ : Fin m → X → ℝ)
    (inv : Eu n → X) (point : Eu n → Eu n) (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p)
    (accel : X → Eu p) (b : Basis (Fin n) ℝ (Eu n)) (y : Eu n) :
    let data := registeredSolvedRecipe base field
    let f := recipeTerminalFrame names data χ inv point axes accel
    let rows := ordinaryPositionOrder names f rfl
    let g := fun i z => field (inv z) i
    let H := registeredSolvedSlotMatrix b g
    ∀ idx : Fin (m+1), let a := registeredFundedPosition names idx
      (if hk : f.kind a=.ordinary then
        (terminalCovectorBasis b).equivFun.symm ((H (point y)).mulVec (Pi.single (rows ⟨a,hk⟩).castSucc 1))
       else fderiv ℝ (f.phase a) (point y)) = fderiv ℝ (g idx) (point y) := by
  intro data f rows g H idx
  refine Fin.lastCases ?_ (fun i => ?_) idx
  · simp [registeredFundedPosition,f,recipeTerminalFrame,recipeKind,recipeRowPhase,data,
      registeredSolvedRecipe,g,Function.comp_def]
  · let a := names.symm (.inl i)
    have ordinary : f.kind a=.ordinary := by simp [f,recipeTerminalFrame,recipeKind,a]
    have slot := ordinaryPositionOrder_slot names f rfl (⟨a,ordinary⟩ : OrdinaryFramePosition f)
    have index : rows ⟨a,ordinary⟩ = i := by
      change names a = Sum.inl (rows ⟨a,ordinary⟩) at slot
      rw [show names a = Sum.inl i from names.apply_symm_apply _] at slot
      exact (Sum.inl.inj slot).symm
    dsimp only
    have ha : registeredFundedPosition names i.castSucc = a := by simp [registeredFundedPosition, a]
    rw [ha]
    rw [dif_pos ordinary,index]
    exact registered_solved_column_first b g (point y) i.castSucc

/-- The same positive D window gives the smoothness of all the actual
coupled fields up to and including its two closed endpoints. -/
theorem native_solved_slot_window («D» : NativeInventory I M n pos) (raw : «D».Inputs → M → ℝ)
    {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin) (mc : MasterChoices n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (b : Basis (Fin n) ℝ E) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (win : NativeExactHeldWindow «D» raw z mc ρ sf θ d ds b metric lo hi δ C code) :
    let A := CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n)))
      (paidSiteColor (n:=n))
    let old := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos (fundedTorusAxis n) z mc «D».name ρ θ raw i x
    ∃ a>0, ∀ ε : ℝ, |ε|≤a → ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => solvedScalarFamily A ds old ε x i) := by
  intro A old
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,hs,_⟩ := win
  refine ⟨a,ha,?_⟩
  intro ε hε i
  exact (ContinuousLinearMap.proj i : (Fin («D».beforePulse+1) → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp (hs ε hε).1

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_solved_recipe_first
#print axioms CriticalEmbedding.SignedPencils.P04.native_solved_slot_window
