import CriticalEmbedding.Feedback.FourthBroad

/-! A measured room only needs a directional test at its actual center and
the displacement of its actual finite columns.  We never change the menu
measure or re-elect a different set of labels closer to a boundary. -/

noncomputable section
open Set Function Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {n k : ℕ} {M Ω : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace Ω] {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)}
  {σ : ℝ} (R : NormalMeanChart S k F e σ)

def registeredMaterialFloor (K γ : ℝ) (count : ℕ) : ℝ :=
  Real.exp (-((K + γ/2) * (Real.log (count + 1 : ℝ)/(γ/2))))

/-- This menu uses the actual column integrals. The label set is fixed
across the entire owner room; no choice from the desired conclusion. -/
def registeredMaterialMenu {s d : ℕ} (positive : 0 < s) (z : R.domain)
    (coordinates : (R.row z.val).ker ≃L[ℝ] E d)
    (law : Fin s → Measure Ω) (mark : Fin s → Ω → MeanAngularMark n)
    (paid : ∀ j, Integrable (fun θ => R.primaryIntegrand z.val (mark j θ)) (law j)) :
    PhysicalMeanMenu R z.val z.property Ω where
  count := s
  count_pos := positive
  dim := d
  coordinates := coordinates
  law := law
  mark := mark
  integrable := paid

/-- Produce a physical mean cover for this very room. The signedness and
the positive-weight bounds come from the same measured vector estimates.
The last identity is for the original solver for every target covector. -/
theorem registered_measured_sheet_cover
    {s d count : ℕ} {K γ : ℝ} (positive : 0 < s) (cap : s ≤ count) (margin : 0 < γ)
    (center : R.domain)
    (coordinates : ∀ z : R.domain, (R.row z.val).ker ≃L[ℝ] E d)
    (law : Fin s → Measure Ω) (mark : R.domain → Fin s → Ω → MeanAngularMark n)
    (paid : ∀ z : R.domain, ∀ j, Integrable (fun θ => R.primaryIntegrand z.val (mark z j θ)) (law j)) :
    let P := fun z => registeredMaterialMenu R positive z (coordinates z) law (mark z) (paid z)
    let vector : R.domain → Fin s → E d := fun z => (P z).vector
    (∀ i, ‖(vector center) i‖ ≤ K) →
    (∀ u : E d, ‖u‖ = 1 → ∃ i, γ ≤ inner ℝ ((vector center) i) u) →
    (∀ z i, ‖(vector z) i - (vector center) i‖ ≤ γ/2) →
    0 < registeredMaterialFloor K γ count ∧
    ∃ (A : (z : R.domain) → PhysicalMeanCover R z.val z.property Ω)
      (labels : ∀ z : R.domain, Fin s ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count)),
      (∀ z b, (A z).menu b = P z) ∧
      (∀ z a, ((A z).menu (labels z a).1).law (labels z a).2 = law a) ∧
      (∀ z a θ, ((A z).menu (labels z a).1).mark (labels z a).2 θ = mark z a θ) ∧
      (∀ z : R.domain, ∀ a, ((A z).menu (labels z a).1).column (labels z a).2 =
        R.primaryColumn z.val (law a) (mark z a)) ∧
      (∀ z b, (A z).mask b = 1 ∧ (A z).guard b = 1) ∧
      (∀ z b, (A z).mask b ≠ 0 → (A z).guard b = 1) ∧
      (∀ z b, ((A z).guard b)^2 ≤ 1) ∧
      (∀ z b j, ((A z).menu b).positiveWeight j ∈
        Icc (registeredMaterialFloor K γ count) (count:ℝ)) ∧
      ∀ (z : R.domain) (grade : ℕ) (C : ℝ) (H : StrongDual ℝ S) (v : (R.row z.val).ker),
        (A z).leading ((A z).selected grade C H) v = H v := by
  intro P vector normed test close
  letI : Nonempty (Fin s) := ⟨⟨0,positive⟩⟩
  have fixed : FourthBroad.Margin (N:=s) (V:=E d) (vector center) γ :=
    FourthBroad.Margin.of_unit positive test
  have live (z : R.domain) : FourthBroad.Margin (N:=s) (V:=E d) (vector z) (γ/2) := by
    have h := FourthBroad.Margin.stable (w:=(vector z)) (ε:=γ/2) fixed (close z)
    rw [show γ-γ/2=γ/2 by ring] at h
    exact h
  have size (z : R.domain) (i : Fin s) : ‖(vector z) i‖ ≤ K + γ/2 := by
    have h := norm_le_norm_sub_add ((vector z) i) ((vector center) i)
    exact h.trans ((add_le_add (close z i) (normed i)).trans_eq (add_comm ..))
  let A : (z : R.domain) → PhysicalMeanCover R z.val z.property Ω := fun z =>
    { count := 1, menu := fun _ => P z, signed := fun _ => (live z).signed (half_pos margin),
      mask := fun _ => 1, guard := fun _ => 1, partition := by simp }
  let labels : ∀ z : R.domain, Fin s ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count) :=
    fun z => {
      toFun := fun a => ⟨0,a⟩
      invFun := fun a => a.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨b,j⟩
        have zero : b = (0:Fin 1) := Subsingleton.elim _ _
        subst b
        rfl }
  refine ⟨Real.exp_pos _,A,labels,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ => rfl,fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl,?_,?_,?_⟩
  · intro z b
    change (1:ℝ)^2 ≤ 1
    exact (one_pow _).le
  · intro z b j
    exact (live z).zero_weight (half_pos margin) (size z) cap j
  · intro z grade C H v
    exact sub_eq_zero.mp ((A z).selected_kills_kernel grade C H v v.property)

#print axioms registered_measured_sheet_cover
end CriticalEmbedding.Endpoint
