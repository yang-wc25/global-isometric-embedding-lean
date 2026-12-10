import CriticalEmbedding.SignedPencils.P03.PhysicalMarkedStressCharts
import CriticalEmbedding.SignedPencils.P03.MeasuredSignedGroupElection

/-!
# The common integral register at the measured signed patch

The lower rank comes from the chosen scalar fields themselves at the
same mark. The image of all integral character readings is the span of
the original basic derivatives. This gives the two bounds on its
dimension, the spanning property for every list of p labels, and the
masked held-square condition in the plane used by the signed election.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Manifold CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped ContDiff BigOperators

section Register

variable {J X : Type*} [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {n p : ℕ}

/-- The basis-free terminal covectors belong to the range of the one
register derivative map even where its rank drops by one. -/
def physicalRegisterLabels (F : (Fin p → ℝ) →ₗ[ℝ] X) (A : Matrix J (Fin p) ℤ) (j : J) : X :=
  F (fun k => (A j k : ℝ))

theorem physicalRegisterLabels_full_minor (F : (Fin p → ℝ) →ₗ[ℝ] X) (A : Matrix J (Fin p) ℤ)
    (hdet : ∀ e : Fin p ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (L : Finset J) (hL : L.card=p) :
    span ℝ (physicalRegisterLabels F A '' (L : Set J))=F.range := by
  let v := characterMaterialVector F A
  have hs := characterMaterialVector_full_span F A hdet L hL
  have he : physicalRegisterLabels F A '' (L : Set J)=F.range.subtype '' (v '' (L : Set J)) := by
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨v j,⟨j,hj,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
      exact ⟨j,hj,rfl⟩
  rw [he,← Submodule.map_span,hs,Submodule.map_top,Submodule.range_subtype]

theorem physicalRegisterLabels_span (F : (Fin p → ℝ) →ₗ[ℝ] X) (A : Matrix J (Fin p) ℤ)
    (hdet : ∀ e : Fin p ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hsize : p≤Fintype.card J) : span ℝ (range (physicalRegisterLabels F A))=F.range := by
  classical
  obtain ⟨L,_,hL⟩ := Finset.exists_subset_card_eq (show p≤(Finset.univ : Finset J).card by simpa using hsize)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨_,rfl⟩
  · rw [← physicalRegisterLabels_full_minor F A hdet L hL]
    apply span_mono
    rintro _ ⟨j,_,rfl⟩
    exact ⟨j,rfl⟩

/-- Use the actual subtype of the span requested by the measured patch,
without choosing or extending a basis of that span. -/
theorem physicalRegisterLabels_span_subtype (F : (Fin p → ℝ) →ₗ[ℝ] X) (A : Matrix J (Fin p) ℤ)
    (hdet : ∀ e : Fin p ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (L : Finset J) (hL : L.card=p) :
    span ℝ (measuredTerminalLabel (physicalRegisterLabels F A) '' (L : Set J))=⊤ := by
  let β := physicalRegisterLabels F A
  let P := span ℝ (range β)
  have hsize : p≤Fintype.card J := by rw [← hL]; exact Finset.card_le_univ L
  have hP : P=F.range := physicalRegisterLabels_span F A hdet hsize
  let w := measuredTerminalLabel β
  have hsub : ∀ (P' : Submodule ℝ X) (w' : J → P'), P'=F.range →
      (∀ j, (w' j : X)=β j) → span ℝ (w' '' (L : Set J))=⊤ := by
    intro P' w' hP' hw'
    subst P'
    have hvec : w'=characterMaterialVector F A := funext fun i => Subtype.ext (hw' i)
    rw [hvec]
    exact characterMaterialVector_full_span F A hdet L hL
  exact hsub P w hP (fun _ => rfl)

/-- Express a register map by its basic covectors. This range equality
does not require linear independence of these covectors. -/
def basicRegisterMap (d : Fin p → X) : (Fin p → ℝ) →ₗ[ℝ] X :=
  Fintype.linearCombination ℝ d

theorem basicRegisterMap_range (d : Fin p → X) :
    (basicRegisterMap d).range=span ℝ (range d) := Fintype.range_linearCombination ℝ d

theorem basicRegisterMap_apply (d : Fin p → X) (a : Fin p → ℝ) :
    basicRegisterMap d a=∑ k, a k • d k := rfl

theorem basicRegisterMap_coordinates (b : Basis (Fin n) ℝ X) {K : Type*} [Fintype K]
    (reg : Fin p → K) (jets : K → ℝ × (Fin n → ℝ)) :
    basicRegisterMap (fun k => b.equivFun.symm (jets (reg k)).2)=characterMaterialMap b reg jets := by
  apply LinearMap.ext
  intro v
  apply b.equivFun.injective
  rw [basicRegisterMap_apply,map_sum]
  change (∑ i, b.equivFun (v i • b.equivFun.symm (jets (reg i)).2)) =
    b.equivFun (b.equivFun.symm _)
  simp only [map_smul,LinearEquiv.apply_symm_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply]

end Register

section PhysicalLift

variable {E H M N J X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {p : ℕ}

/-- Express a material register derivative in an arbitrary fixed chart of
the full cotangent fiber. No basis of the terminal span is chosen. -/
def actualBasicRegister (g : N → M → ℝ) (basic : Fin p → N) (x : M)
    (σ : StrongDual ℝ (TangentSpace I x) ≃ₗ[ℝ] X) : (Fin p → ℝ) →ₗ[ℝ] X :=
  basicRegisterMap (fun i => σ (mvfderiv I (g (basic i)) x))

theorem actualBasicRegister_range (g : N → M → ℝ) (basic : Fin p → N) (x : M)
    (σ : StrongDual ℝ (TangentSpace I x) ≃ₗ[ℝ] X) :
    (actualBasicRegister g basic x σ).range =
      (span ℝ (range fun i => mvfderiv I (g (basic i)) x)).map σ.toLinearMap := by
  rw [actualBasicRegister,basicRegisterMap_range,Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

/-- For a finite tuple of differentiable real scalar fields the k-th
component of its derivative is the derivative of the k-th field. -/
private theorem register_tuple_derivative (g : N → M → ℝ) (basic : Fin p → N)
    (x : M) (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (g (basic i)) x)
    (k : Fin p) (v : TangentSpace I x) :
    mvfderiv I (g (basic k)) x v=
      (mfderiv I 𝓘(ℝ,Fin p → ℝ) (fun y i => g (basic i) y) x v) k := by
  let ψ := fun (y : M) (i : Fin p) => g (basic i) y
  let L : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have hψ : MDifferentiableAt I 𝓘(ℝ,Fin p → ℝ) ψ x := mdifferentiableAt_pi_space.mpr hg
  have hd := L.hasFDerivAt.hasMFDerivAt.comp x hψ.hasMFDerivAt
  exact DFunLike.congr_fun hd.mfderiv v

/-- The named label is exactly the derivative of the physical scalar
integer lift. All labels are evaluated on one tuple of basic fields. -/
theorem actualBasicRegister_character (g : N → M → ℝ) (basic : Fin p → N)
    (x : M) (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace I x) ≃ₗ[ℝ] X)
    (A : Matrix J (Fin p) ℤ) (j : J) :
    physicalRegisterLabels (actualBasicRegister g basic x σ) A j=
      σ (mvfderiv I (fun y => dotProduct (fun k => (A j k : ℝ)) (fun k => g (basic k) y)) x) := by
  let ψ := fun (y : M) (k : Fin p) => g (basic k) y
  have hψ : MDifferentiableAt I 𝓘(ℝ,Fin p → ℝ) ψ x := mdifferentiableAt_pi_space.mpr hg
  let s := fun (k : Fin p) => (A j k : ℝ) • mvfderiv I (g (basic k)) x
  have hs : physicalRegisterLabels (actualBasicRegister g basic x σ) A j=σ (∑ k,s k) := by
    change ∑ k, (A j k : ℝ) • σ (mvfderiv I (g (basic k)) x)=_
    simp only [s,map_sum,map_smul]
  rw [hs]
  apply congrArg σ
  apply ContinuousLinearMap.ext
  intro v
  have h := mfderiv_integerSlowReading (A j) ψ x hψ v
  change (∑ k,s k) v=mfderiv I 𝓘(ℝ,ℝ) (fun y => dotProduct (fun k => (A j k : ℝ)) (ψ y)) x v
  rw [h]
  simp only [s,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,dotProduct,
    register_tuple_derivative g basic x hg]
  rfl

/-- Reading the basic field derivatives on a primal tangent frame gives
precisely the finite jet used in the raw score matrix. -/
theorem actualBasicRegister_in_jet_coordinates (g : N → M → ℝ) (basic : Fin p → N)
    (x : M) (σ : StrongDual ℝ (TangentSpace I x) ≃ₗ[ℝ] X) {n : ℕ}
    (b : Basis (Fin n) ℝ X) :
    actualBasicRegister g basic x σ=characterMaterialMap b id (fun i =>
      (g (basic i) x,b.equivFun (σ (mvfderiv I (g (basic i)) x)))) := by
  rw [← basicRegisterMap_coordinates]
  change basicRegisterMap (fun i => σ (mvfderiv I (g (basic i)) x))=
    basicRegisterMap (fun i => b.equivFun.symm (b.equivFun (σ (mvfderiv I (g (basic i)) x))))
  simp only [LinearEquiv.symm_apply_apply]

end PhysicalLift

section MaterialElection

variable {E H M N D Site J X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [Fintype N] [Countable D] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ}
    {g : N → M → ℝ} {joint : Fin (2*(n/2)) ↪ N} {basic : Fin (n/20) ↪ N}
    {color : Fin (2*(n/2)) → Bool} {count : D → ℕ} {live : ∀ d, Fin (count d) ↪ N}
    {active : D → Finset Site} {name : Site → Finset (Fin (2*(n/2)))}

private local instance prsSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

theorem actualBasicRegister_dimension (h : MaterialRankInertia I g joint basic color count live active name)
    (x : M) (σ : StrongDual ℝ (TangentSpace I x) ≃ₗ[ℝ] X) :
    n/20-1≤finrank ℝ (actualBasicRegister g basic x σ).range ∧
      finrank ℝ (actualBasicRegister g basic x σ).range≤n/20 := by
  refine ⟨?_,characterMaterialPlane_finrank _⟩
  let S := span ℝ (range fun i => mvfderiv I (g (basic i)) x)
  rw [actualBasicRegister_range,← (σ.submoduleMap S).finrank_eq]
  exact h.basicSpan x

/-- The two possible ranks, and every p-label spanning test, hold
simultaneously in the very plane defined by the elected integer lifts. -/
theorem material_terminal_labels_from_basicSpan
    (h : MaterialRankInertia I g joint basic color count live active name)
    (x : M) (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace I x) ≃ₗ[ℝ] X) (A : Matrix J (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hJ : Fintype.card J=4*n) :
    let β := fun j => σ (mvfderiv I (fun y => dotProduct (fun k => (A j k : ℝ)) (fun k => g (basic k) y)) x)
    let P := span ℝ (range β)
    P=(actualBasicRegister g basic x σ).range ∧ n/20-1≤finrank ℝ P ∧ finrank ℝ P≤n/20 ∧
      ∀ L : Finset J, L.card=n/20 → span ℝ (measuredTerminalLabel β '' (L : Set J))=⊤ := by
  intro β P
  let F := actualBasicRegister g basic x σ
  have he : β=physicalRegisterLabels F A := funext fun j => (actualBasicRegister_character g basic x hg σ A j).symm
  have hP : P=F.range := by
    change span ℝ (range β)=_
    rw [he]
    exact physicalRegisterLabels_span F A hdet (by omega)
  obtain ⟨hl,hu⟩ := actualBasicRegister_dimension h x σ
  refine ⟨hP,by rwa [hP],by rwa [hP],?_⟩
  intro L hL
  rw [he]
  exact physicalRegisterLabels_span_subtype F A hdet L hL

/-- In any ambient coordinates these are the actual held square rows
computed from the values and firsts of the basic scalar fields. No
independent array of label measurements occurs in the equality. -/
theorem actualRegister_measured_square (x : M) (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace I x) ≃ₗ[ℝ] X) (A : Matrix J (Fin (n/20)) ℤ)
    (b : Basis (Fin n) ℝ X) (j : J) (q : PencilStressCoordinates n) :
    let jet := fun i => (g (basic i) x,b.equivFun (σ (mvfderiv I (g (basic i)) x)))
    let β := σ (mvfderiv I (fun y => dotProduct (fun k => (A j k : ℝ)) (fun k => g (basic k) y)) x)
    measuredSquareRow b β q=dotProduct (optionalCharacterRows A id jet j) q := by
  intro jet β
  have he : β=physicalRegisterLabels (actualBasicRegister g basic x σ) A j :=
    (actualBasicRegister_character g basic x hg σ A j).symm
  rw [he,actualBasicRegister_in_jet_coordinates g basic x σ b]
  exact measuredSquareRow_integer_character b A id jet j q

/-- The five terminal-label inputs of the signed patch theorem now use
one scalar register and one masked score floor. The lower rank is the
original material election's basicSpan and the score kernel is the
actual measured table at this mark. -/
theorem physical_register_signed_inputs
    (h : MaterialRankInertia I g joint basic color count live active name)
    (x : M) (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace I x) ≃ₗ[ℝ] X) (A : Matrix J (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hJ : Fintype.card J=4*n)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E₀ : V ≃ₗ[ℝ] PencilStressCoordinates n) (b : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (mask : J → ℝ) (loss cost : ℕ) (hn : 6400*(cost+1) ≤ n)
    (hcost : loss^2 ≤ cost*n) (hmask : (Finset.univ.filter fun j => mask j=0).card ≤ loss)
    (κ : ℝ) (hκ : 0 < κ)
    (hfloor : let jet := fun i => (g (basic i) x,b.equivFun (σ (mvfderiv I (g (basic i)) x)))
      ∀ L : Finset J, L.card=(31*n+9)/10 → ∀ q : V, B (E₀ q)=0 →
      κ * ‖q‖^2 ≤ ∑ j∈L, (mask j * dotProduct (optionalCharacterRows A id jet j) (E₀ q))^2) :
    let β := fun j => σ (mvfderiv I (fun y => dotProduct (fun k => (A j k : ℝ)) (fun k => g (basic k) y)) x)
    let P := span ℝ (range β)
    n/20-1 ≤ finrank ℝ P ∧ finrank ℝ P ≤ n/20 ∧
      (∀ L : Finset J, L.card=n/20 → span ℝ (measuredTerminalLabel β '' (L : Set J))=⊤) ∧
      (31*n+9)/10+n/20 ≤ (Finset.univ.filter fun j => mask j ≠ 0).card+1 ∧
      ∀ L : Finset J, L.card=(31*n+9)/10 →
        span ℝ (heldCubicSquare (measuredHeldForms b B) P (measuredTerminalLabel β) mask '' (L : Set J))=⊤ := by
  classical
  intro β P
  obtain ⟨_,hl,hu,hspan⟩ := material_terminal_labels_from_basicSpan h x hg σ A hdet hJ
  have hc := (measured_active_character_budget mask hJ hn hcost hmask).2
  refine ⟨hl,hu,hspan,hc,?_⟩
  intro L hL
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_injective E₀.toLinearMap E₀.injective
  let row (j : J) := (measuredSquareRow b (β j)).comp E₀.toContinuousLinearEquiv.toContinuousLinearMap
  apply measuredSquare_span_of_masked_floor E₀ b B P (measuredTerminalLabel β) mask L row (fun _ _ => rfl) κ hκ
  intro q hq
  let jet := fun i => (g (basic i) x,b.equivFun (σ (mvfderiv I (g (basic i)) x)))
  have he (j : J) : row j q=dotProduct (optionalCharacterRows A id jet j) (E₀ q) :=
    actualRegister_measured_square x hg σ A b j (E₀ q)
  simpa only [he] using hfloor L hL q hq

/-- With the actual full coefficient frame, the same five conclusions
hold on the moving material operator used before passing to the signed
kernel. Thus the root election may take its labels directly from the
selected potentials with no separate identification of the held dual. -/
theorem physical_register_signed_inputs_on_frame
    (h : MaterialRankInertia I g joint basic color count live active name)
    (x : M) (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace I x) ≃ₗ[ℝ] X) (A : Matrix J (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hJ : Fintype.card J=4*n)
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (E₀ : V ≃ₗ[ℝ] PencilStressCoordinates n) (b : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (frame : Z →L[ℝ] PencilStressCoordinates n) (hf : frame.range=B.ker)
    (mask : J → ℝ) (loss cost : ℕ) (hn : 6400*(cost+1) ≤ n)
    (hcost : loss^2 ≤ cost*n) (hmask : (Finset.univ.filter fun j => mask j=0).card ≤ loss)
    (κ : ℝ) (hκ : 0 < κ)
    (hfloor : let jet := fun i => (g (basic i) x,b.equivFun (σ (mvfderiv I (g (basic i)) x)))
      ∀ L : Finset J, L.card=(31*n+9)/10 → ∀ q : V, B (E₀ q)=0 →
      κ * ‖q‖^2 ≤ ∑ j∈L, (mask j * dotProduct (optionalCharacterRows A id jet j) (E₀ q))^2) :
    let T := measuredStressMaterialOperator frame b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
    let W := materialCubicHeld T
    let β := fun j => σ (mvfderiv I (fun y => dotProduct (fun k => (A j k : ℝ)) (fun k => g (basic k) y)) x)
    let P := span ℝ (range β)
    n/20-1 ≤ finrank ℝ P ∧ finrank ℝ P ≤ n/20 ∧
      (∀ L : Finset J, L.card=n/20 → span ℝ (measuredTerminalLabel β '' (L : Set J))=⊤) ∧
      (31*n+9)/10+n/20 ≤ (Finset.univ.filter fun j => mask j ≠ 0).card+1 ∧
      ∀ L : Finset J, L.card=(31*n+9)/10 → (∀ j∈L, mask j ≠ 0) →
        span ℝ (heldCubicSquare W P (measuredTerminalLabel β) mask '' (L : Set J))=⊤ := by
  intro T W β P
  obtain ⟨hl,hu,hspan,hcard,herase⟩ := physical_register_signed_inputs h x hg σ A hdet hJ
    E₀ b B mask loss cost hn hcost hmask κ hκ hfloor
  refine ⟨hl,hu,hspan,hcard,?_⟩
  intro L hL _
  have hW : W=measuredHeldForms b B := measuredStressMaterialOperator_held b B frame hf
  rw [hW]
  exact herase L hL

end MaterialElection

section MovingRegister

variable {S J K X : Type*} [Fintype J] [Fintype K]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n p : ℕ}

/-- A single nominal label is smooth on the joint material chart, even
across changes in the dimension of the terminal span. -/
theorem moving_characterRegister_contDiffOn (b : Basis (Fin n) ℝ X) (A : Matrix J (Fin p) ℤ)
    (reg : Fin p → K) (O : Set S) (jet : S → K → ℝ × (Fin n → ℝ))
    (hjet : ContDiffOn ℝ ∞ jet O) (j : J) :
    ContDiffOn ℝ ∞ (fun s => physicalRegisterLabels (characterMaterialMap b reg (jet s)) A j) O := by
  let f := b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (characterJetFirst (A j) reg)
  have he (z : K → ℝ × (Fin n → ℝ)) :
      physicalRegisterLabels (characterMaterialMap b reg z) A j=f z := by
    apply b.equivFun.injective
    change b.equivFun (characterMaterialMap b reg z (fun k => (A j k : ℝ)))=
      b.equivFun (b.equivFun.symm (characterJetFirst (A j) reg z))
    rw [characterMaterialMap_row,LinearEquiv.apply_symm_apply]
  exact (f.contDiff.comp_contDiffOn hjet).congr (fun s _ => he (jet s))

end MovingRegister

section SameAffineRegister

open scoped AtlasParameterInstances

variable {E H M N K J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [Fintype N] [Fintype K] [Fintype J] {n p r k : ℕ}

private local instance prsTangentNormed (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance prsTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance prsTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- Use the true derivative of the original material chart to identify
the manifold register with the same affine jet array used by raw
deletion. This also identifies each terminal scalar derivative with
the concrete finite vector characterJetFirst in those coordinates. -/
theorem affine_material_register_identification
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ l))
    (b : Basis (Fin n) ℝ E) (c x : M) (hx : x∈(extChartAt I c).source)
    (protectedNames : Finset (Fin k)) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (reg : Fin r → K) (chars : Matrix J (Fin r) ℤ) (t : Fin p → ℝ) :
    let e := extChartAt I c
    let g := affineGlobalField A f₀ (coords t)
    let basic := fun i => names (Sum.inl (reg i))
    let spec := specialJetReadout names (affineMaterialReadings A coords f₀ b c (t,e x))
    ∃ T : TangentSpace I x ≃L[ℝ] E, T.toContinuousLinearMap=mvfderiv I e x ∧
      let σ := physicalCovectorCoordinates (b.map T.symm.toLinearEquiv)
      (∀ i, σ (mvfderiv I (g (basic i)) x)=(spec (reg i)).2) ∧
      (actualBasicRegister g basic x σ=characterMaterialMap (Pi.basisFun ℝ (Fin n)) reg spec) ∧
      ∀ j, σ (mvfderiv I (fun y => dotProduct (fun i => (chars j i : ℝ)) (fun i => g (basic i) y)) x)=
        characterJetFirst (chars j) reg spec := by
  intro e g basic spec
  obtain ⟨D,hD⟩ := isInvertible_mfderiv_extChartAt hx
  let T := D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x))
  have hT : T.toContinuousLinearMap=mvfderiv I e x := by
    unfold mvfderiv
    rw [← hD]
    rfl
  refine ⟨T,hT,?_⟩
  let σ := physicalCovectorCoordinates (b.map T.symm.toLinearEquiv)
  have hd (i) : MDifferentiableAt I 𝓘(ℝ,ℝ) (g (basic i)) x :=
    ((hf _).add (finiteJetField_contMDiff A (coords t) _)).mdifferentiableAt (by simp)
  have hi (i) : σ (mvfderiv I (g (basic i)) x)=(spec (reg i)).2 := by
    funext a
    change mvfderiv I (g (basic i)) x (T.symm (b a))=
      fderiv ℝ (g (basic i) ∘ e.symm) (e x) (b a)
    rw [mvfderiv_eq_chart_first hx (hd i),← hT]
    change fderiv ℝ (g (basic i) ∘ e.symm) (e x) (T (T.symm (b a)))=_
    rw [T.apply_symm_apply]
  have hmap : actualBasicRegister g basic x σ=characterMaterialMap (Pi.basisFun ℝ (Fin n)) reg spec := by
    rw [← basicRegisterMap_coordinates]
    change basicRegisterMap (fun i => σ (mvfderiv I (g (basic i)) x))=_
    congr 1
    funext i
    simpa using hi i
  refine ⟨hi,hmap,?_⟩
  intro j
  refine (actualBasicRegister_character g basic x hd σ chars j).symm.trans ?_
  rw [hmap]
  funext a
  have h := congrFun (characterMaterialMap_row (Pi.basisFun ℝ (Fin n)) reg spec (chars j)) a
  change (Pi.basisFun ℝ (Fin n)).repr _ a=characterJetFirst (chars j) reg spec a at h
  simpa only [Pi.basisFun_repr, physicalRegisterLabels] using h

end SameAffineRegister

end CriticalEmbedding.SignedPencils.P03
