import CriticalEmbedding.Coefficients.RewrittenMasterSparse
import CriticalEmbedding.Coefficients.InstalledPaidWindow

/-! Full source independence for the actual master rows. The group
Hessians are evaluated on the true public firsts and the site amplitudes
vanish on each disabled receiver. The short and long tests refer to the
same globally rewritten scalar functions. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.LargeSupport
  Incidence.DetectorElection Continuation
open DenseRewrittenFunding
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ U V M E H O G Q T X : Type*} {n m k f h p v q : ℕ}

section Coordinates

variable [AddCommGroup X] [Module ℝ X]

def bilinearCoordinates (b : Module.Basis (Fin n) ℝ X) :
    (X →ₗ[ℝ] X →ₗ[ℝ] ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun B i j := B (b i) (b j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bilinearCoordinates_injective (b : Module.Basis (Fin n) ℝ X) : Function.Injective (bilinearCoordinates b) := by
  intro a c he
  apply b.ext
  intro i
  apply b.ext
  intro j
  exact congrFun (congrFun he i) j

private theorem square_in_basis {J : Type*} [Fintype J] (b : Module.Basis (Fin n) ℝ X)
    (α : J → X →ₗ[ℝ] ℝ) (r : J → ℝ) (ξ : X →ₗ[ℝ] ℝ)
    (read : ξ = linearMaterialFirst r α) :
    bilinearCoordinates b (ξ.smulRight ξ) = evaluate (basisFirstMatrix b α) (Funded.covectorSquare r) := by
  have rows : bilinearCoordinates b (ξ.smulRight ξ) =
      Funded.covectorSquare ((basisFirstMatrix b α).mulVec r) := by
    apply Matrix.ext
    intro i j
    change ξ (b i) * ξ (b j) = (basisFirstMatrix b α).mulVec r i * (basisFirstMatrix b α).mulVec r j
    rw [read,basisFirstMatrix_mulVec,basisFirstMatrix_mulVec]
  exact rows.trans (FundedMaterial.evaluate_square (basisFirstMatrix b α) r).symm

private theorem zero_of_coordinate_relation (b : Module.Basis (Fin n) ℝ X)
    (A : Fin q → X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (rows : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (reads : ∀ i, bilinearCoordinates b (A i) = rows i) (w : Fin q → ℝ)
    (zero : combination rows w = 0) : (∑ i, w i • A i) = 0 := by
  apply bilinearCoordinates_injective b
  simpa only [map_sum,map_smul,reads,map_zero,combination] using
    (show combination rows w = 0 from zero)

end Coordinates

section Group

variable [Fintype O] [Fintype Q] [Fintype T] [Fintype G]

def groupEmbedding (a : Fin 2) (g : G) : Fin 2 ↪ FullVertex O G Q T where
  toFun u := .inr (a,.inr (g,u))
  inj' := fun i j he => congrArg Prod.snd (Sum.inr.inj (congrArg Prod.snd (Sum.inr.inj he)))

theorem hessian_off_group (θ φ : Fin 2 → G → ℝ) (a : Fin 2) (g : G) (i j : FullVertex O G Q T)
    (h : i ∉ range (groupEmbedding a g) ∨ j ∉ range (groupEmbedding a g)) :
    tableHessian θ φ a g i j = 0 := by
  rcases i with i | ⟨b, i | ⟨s,x⟩⟩ <;> rcases j with j | ⟨b',j | ⟨s',y⟩⟩ <;> try rfl
  have hn : ¬ (b = a ∧ b' = a ∧ s = g ∧ s' = g) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact h.elim (fun z => z ⟨x,rfl⟩) (fun z => z ⟨y,rfl⟩)
  exact if_neg hn

theorem hessian_eq_padded_group (θ φ : Fin 2 → G → ℝ) (a : Fin 2) (g : G) :
    tableHessian (O := O) (Q := Q) (T := T) θ φ a g =
      paddedSquare (groupEmbedding a g) (primaryHessian (θ a g) (φ a g)) := by
  let f : Fin 2 ↪ FullVertex O G Q T := groupEmbedding a g
  let block : Matrix (Fin 2) (Fin 2) ℝ := primaryHessian (θ a g) (φ a g)
  ext i j
  by_cases hi : i ∈ range f
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ range f
    · obtain ⟨j,rfl⟩ := hj
      have read : tableHessian θ φ a g (f i) (f j) = block i j := by
        change (if a=a ∧ a=a ∧ g=g ∧ g=g then block i j else 0) = block i j
        exact if_pos ⟨rfl,rfl,rfl,rfl⟩
      exact read.trans (paddedSquare_inside f block i j).symm
    · exact (hessian_off_group θ φ a g _ _ (Or.inr hj)).trans (paddedSquare_outside _ _ _ _ (Or.inr hj)).symm
  · exact (hessian_off_group θ φ a g _ _ (Or.inl hi)).trans (paddedSquare_outside _ _ _ _ (Or.inl hi)).symm

private theorem two_covector_coordinates [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin n) ℝ X) (ξ : Fin 2 → X →ₗ[ℝ] ℝ) (θ φ : ℝ) :
    bilinearCoordinates b (groupTensor ξ θ φ) =
      evaluate (basisFirstMatrix b ξ) (primaryHessian θ φ) := by
  apply Matrix.ext
  intro i j
  change (∑ a : Fin 2, ∑ c : Fin 2,
      primaryHessian θ φ a c • (ξ a).smulRight (ξ c)) (b i) (b j) =
    ∑ c : Fin 2, (∑ a : Fin 2, ξ a (b i) * primaryHessian θ φ a c) * ξ c (b j)
  simp only [Fin.sum_univ_two,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,smul_eq_mul]
  ring

private theorem coordinates_on_embedding [AddCommGroup X] [Module ℝ X] {J : Type*} [Fintype J]
    (b : Module.Basis (Fin n) ℝ X) (α : J → X →ₗ[ℝ] ℝ) (f : Fin 2 ↪ J) (θ φ : ℝ) :
    bilinearCoordinates b (groupTensor (fun i => α (f i)) θ φ) =
      evaluate (basisFirstMatrix b α) (paddedSquare f (primaryHessian θ φ)) := by
  let P := basisFirstMatrix b α
  have columns : basisFirstMatrix b (fun i => α (f i)) = P.submatrix id f := rfl
  have coordinates := two_covector_coordinates b (fun i => α (f i)) θ φ
  rw [columns] at coordinates
  exact coordinates.trans (evaluate_paddedSquare f P (primaryHessian θ φ)).symm

/-- Exactly two physical covectors enter each two-by-two public group
Hessian. This identity is valid at all angles, including a zero entry. -/
theorem hessian_in_basis [AddCommGroup X] [Module ℝ X] (b : Module.Basis (Fin n) ℝ X)
    (α : FullVertex O G Q T → X →ₗ[ℝ] ℝ) (θ φ : Fin 2 → G → ℝ) (a : Fin 2) (g : G) :
    bilinearCoordinates b (groupTensor (fun j => α (groupEmbedding a g j)) (θ a g) (φ a g)) =
      evaluate (basisFirstMatrix b α) (tableHessian θ φ a g) := by
  rw [hessian_eq_padded_group]
  exact coordinates_on_embedding b α (groupEmbedding a g) (θ a g) (φ a g)

end Group

variable [Fintype I₀] [Fintype V] [Fintype U] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- Intrinsic measurement tensors, before the small positive coupling.
No local tangent basis or supplementary first occurs in this formula. -/
def intrinsicMasterRows (F : Fin q → M → ℝ) (G : Fin 2 → Fin k → Fin 2 → M → ℝ)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ) (C : Matrix (Fin k) (Fin m) ℝ)
    (V : Fin q → Fin m → ℝ) (θ φ : Fin 2 → Fin k → ℝ) (x : M) (i : Fin q) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  D i • intrinsicScalarSquare (I := I) (F i) x + (δ*z i) •
    ∑ g, C.mulVec (V i) g • groupTensor (fun j => intrinsicScalarFirst (I := I) (G (receiver i) g j) x)
      (θ (receiver i) g) (φ (receiver i) g)

theorem master_material_coordinates (pos : 0<n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (name : Fin q ≃ FullPositions n pos I₀) (w : CharacterNumbers n U V (Bank n))
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hθ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i)) (hnn : ∀ i y, 0 ≤ θ i y)
    (x : M) (β : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    let G := characterPhysicalFields w (fun j => raw (.inl j))
    let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
    let o := activeLine ρ x
    let en := fun a => θ a x = 0
    let P := materialMasterPlane pos layout c w raw ρ θ x β
    let B := fundedSquares layout en (keptScale c o) (name.trans (fullEquiv o))
    MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf →
    (∀ i, bilinearCoordinates β (intrinsicScalarSquare (I := I) (F (name i)) x) = actualRows P B i) ∧
    ∀ u v : Fin 2 → Fin (count n) → ℝ, ∀ a g,
      bilinearCoordinates β (groupTensor (fun j => intrinsicScalarFirst (I := I) (G (.inr (a,.inr (g,j)))) x)
        (u a g) (v a g)) = evaluate P (tableHessian u v a g) := by
  intro G F o en P B prog
  let supply (j : Edge (oldIncidence pos)) := raw (.inr (.inl j))
  let bank (a : Fin 2) (j : PaidName (Quints n) (Triples n)) := raw (.inr (.inr (a,j)))
  let S := starFields o c G ρ supply
  let fields := rewrittenFundedFields layout S θ bank
  let α := fun j => intrinsicScalarFirst (I := I) (fields j) x
  have smooth i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hr _)
  constructor
  · intro i
    let r := tableFirst layout en (old (keptScale c o)) (fallback (keptScale c o)) (fullEquiv o (name i))
    have hfirst : intrinsicScalarFirst (I := I) (F (name i)) x = linearMaterialFirst r α :=
      (scalar_first_on_graph layout c G ρ sf supply θ bank prog smooth (fun _ => hr _) x (name i)).trans
        (rewrittenFundedScalar_first layout (keptScale c o) S θ bank
          (starFields_smooth o c G ρ supply smooth prog.smooth (fun _ => hr _)) hθ (fun _ _ => hr _) hnn x _)
    exact square_in_basis β α r (intrinsicScalarFirst (I:=I) (F (name i)) x) hfirst
  · intro u v a g
    exact hessian_in_basis β α u v a g

/-- Taking a vanishing signed sum in intrinsic tensors and taking it in
the actual full matrix of firsts are equivalent, including the public
Hessians. -/
theorem signed_master_zero_iff {X O Q T : Type*} [AddCommGroup X] [Module ℝ X] [Fintype O] [Fintype Q] [Fintype T]
    {k : ℕ} (b : Module.Basis (Fin n) ℝ X) (A : Fin q → X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (H : Fin 2 → Fin k → X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (P : Matrix (Fin n) (FullVertex O (Fin k) Q T) ℝ)
    (B : Fin q → Matrix (FullVertex O (Fin k) Q T) (FullVertex O (Fin k) Q T) ℝ)
    (u v : Fin 2 → Fin k → ℝ) (ba : ∀ i, bilinearCoordinates b (A i) = actualRows P B i)
    (he : ∀ a g, bilinearCoordinates b (H a g) = evaluate P (tableHessian u v a g))
    (w : Fin q → ℝ) (c : Fin 2 → Fin k → ℝ) :
    (∑ i, w i • A i) + (∑ a, ∑ g, c a g • H a g) = 0 ↔
      evaluate P (combination B w + ∑ a, combination (tableHessian u v a) (c a)) = 0 := by
  let ev : Matrix (FullVertex O (Fin k) Q T) _ ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := {
    toFun := evaluate P
    map_add' := fun x y => by simp [evaluate,Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun s x => by simp [evaluate,Matrix.mul_smul,Matrix.smul_mul] }
  have eq : bilinearCoordinates b ((∑ i, w i • A i) + (∑ a, ∑ g, c a g • H a g)) =
      ev (combination B w + ∑ a, combination (tableHessian u v a) (c a)) := by
    simp only [map_add,map_sum,map_smul,ba,he,combination]
    rfl
  rw [← (bilinearCoordinates_injective b).eq_iff, map_zero,eq]
  rfl

private theorem independent_of_computed_rows {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (read : A →ₗ[ℝ] B) (family : Fin q → A) (rows : Fin q → B)
    (value : ∀ i, read (family i) = rows i)
    (kernel : ∀ w : Fin q → ℝ, (∑ i, w i • rows i) = 0 → w = 0) :
    LinearIndependent ℝ family := by
  apply Fintype.linearIndependent_iff.mpr
  intro w zero i
  have eqn := congrArg read zero
  change read (∑ j, w j • family j) = read 0 at eqn
  simp only [map_sum, map_smul, value, map_zero] at eqn
  exact congrFun (kernel w eqn) i

private theorem independent_from_basis_rows {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin n) ℝ W) (A : Fin q → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (K : Fin 2 → Fin k → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (base : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (groups : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (recv : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (v : Fin q → Fin m → ℝ)
    (br : ∀ i, bilinearCoordinates b (A i) = base i)
    (kr : ∀ a g, bilinearCoordinates b (K a g) = groups a g)
    (independent : Function.Injective (combinationLinearMap (masterRows base recv D z δ C v groups))) :
    LinearIndependent ℝ (fun i => D i • A i + (δ*z i) • ∑ g, C.mulVec (v i) g • K (recv i) g) := by
  let Γ := fun i => D i • A i + (δ*z i) • ∑ g, C.mulVec (v i) g • K (recv i) g
  have coords (i) : bilinearCoordinates b (Γ i) = masterRows base recv D z δ C v groups i := by
    simp only [Γ,masterRows,map_add,map_sum,map_smul,br,kr]
  let rows := masterRows base recv D z δ C v groups
  have kernel (w : Fin q → ℝ) (zero : (∑ j, w j • rows j) = 0) : w = 0 := by
    apply independent
    change combinationLinearMap rows w = combinationLinearMap rows 0
    rw [map_zero]
    exact zero
  exact independent_of_computed_rows (bilinearCoordinates b) Γ rows coords kernel

/-- Separate the two rank tests while the rewritten vertex set is still arbitrary. -/
private theorem rows_of_master_tests {S Y Z V₀ W : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype V₀] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin n) ℝ W)
    (A : Fin q → W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (K : Fin 2 → Fin (m+12) → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (layout : Fin 2 → Layout (Fin (m+12)) Z V₀) (en : Fin 2 → Prop)
    (old : S → Y → ℝ) (fallback : Fin 2 → PaidName Z V₀ → Y → ℝ)
    (name : Fin q ≃ FullName S Z V₀) (recv : Fin q → Fin 2) (D z : Fin q → ℝ)
    (δ : ℝ) (hδ : δ≠0) (C : Matrix (Fin (m+12)) (Fin m) ℝ) (v : Fin q → Fin m → ℝ)
    (u v' : Fin 2 → Fin (m+12) → ℝ) (P : Matrix (Fin n) (FullVertex Y (Fin (m+12)) Z V₀) ℝ)
    (unrelated : Finset (Fin q)) (distance : CodeHasDistance C) :
    let B := fun i => Funded.covectorSquare (tableFirst layout en old fallback (name i))
    let H := tableHessian (O:=Y) (Q:=Z) (T:=V₀) u v'
    (∀ i, bilinearCoordinates b (A i) = actualRows P B i) →
    (∀ a g, bilinearCoordinates b (K a g) = evaluate P (H a g)) →
    DetectsRelations (actualRows P B) recv D z v →
    (∀ a, ¬ en a → ∀ i, recv i=a → z i=0) →
    (∀ wt, unrelatedCount unrelated wt≤3*n → ∀ coeff : Fin 2 → Fin (m+12) → ℝ,
      let F := combination B wt + ∑ a, combination (H a) (coeff a)
      evaluate P F=0 → F.rank≤2) →
    (∀ w : Fin q → ℝ, 3*n<unrelatedCount unrelated (fun i => D i*w i) → ∀ out : Fin 2 → Fin m → ℝ,
      (∑ i,(D i*w i) • A i) + (∑ a,∑ g,C.mulVec (out a) g • K a g)≠0) →
    LinearIndependent ℝ (fun i => D i • A i + (δ*z i) • ∑ g, C.mulVec (v i) g • K (recv i) g) := by
  intro B H br kr detects off short long
  have rank (w : Fin q → ℝ) :
      let F := tableFormal layout en old fallback name recv D z δ C v u v' w
      evaluate P F=0 → F.rank≤2 := by
    intro F zero
    let wt := fun i => D i*w i
    let out := actualMasterOutput recv z v δ w
    let coeff := fun a => C.mulVec (out a)
    by_cases small : unrelatedCount unrelated wt≤3*n
    · exact short wt small coeff zero
    · exact ((long w (lt_of_not_ge small) out)
        ((signed_master_zero_iff b A K P B u v' br kr wt coeff).mpr zero)).elim
  have faithful := actual_table_independent layout en old fallback name recv D z δ hδ C v u v' P
    distance detects off rank
  exact independent_from_basis_rows b A K (actualRows P B) (fun a g => evaluate P (H a g))
    recv D z δ C v br kr faithful

private theorem master_independent_at (pos : 0<n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (num : CharacterNumbers n U V (Bank n)) (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hθ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i)) (hnn : ∀ i x,0≤θ i x)
    (x : M) (β : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (recv : Fin (f+1) → Fin 2) (amp : Fin (f+1) → M → ℝ) (pulse : Fin (f+1))
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (v : Fin (f+1) → Fin (colors n) → ℝ)
    (s : ℝ) (hs : 0<s) (δ : ℝ) (hδ : δ≠0) (u v' : Fin 2 → Fin (count n) → ℝ)
    (distance : CodeHasDistance C) :
    let G := characterPhysicalFields num (fun i => raw (.inl i))
    let pub := fun a g (i : Fin 2) => G (.inr (a,.inr (g,i)))
    let F := fun i => scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ
      (fun a j => raw (.inr (.inr (a,j)))) (name i)
    let o := activeLine ρ x
    let en := fun a => θ a x=0
    let scale := keptScale c o
    let names := name.trans (fullEquiv (inc := oldIncidence pos) o)
    let P := materialMasterPlane pos layout c num raw ρ θ x β
    let D := pulseDiagonal pulse s
    let A := fun i => intrinsicScalarSquare (I:=I) (F i) x
    let K := fun a g => groupTensor (fun j => intrinsicScalarFirst (I:=I) (pub a g j) x) (u a g) (v' a g)
    MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf →
    DetectsScalarRows I F recv pulse amp v →
    (∀ a,θ a x≠0 → ∀ i,recv i=a → amp i x=0) →
    (∀ wt, unrelatedCount (ordinarySlots name) wt≤3*n → ∀ coeff,
      let Z := masterEquation layout en scale names wt coeff u v'
      evaluate P Z=0 → Z.rank≤2) →
    (∀ w : Fin (f+1) → ℝ,3*n<unrelatedCount (ordinarySlots name) (fun i => D i*w i) → ∀ out : Fin 2 → Fin (colors n) → ℝ,
      (∑ i,(D i*w i) • A i) + (∑ a,∑ g,C.mulVec (out a) g • K a g)≠0) →
    LinearIndependent ℝ (intrinsicMasterRows (I:=I) F pub recv D (fun i => amp i x) δ C v u v' x) := by
  intro G pub F o en scale names P D A K prog det off short long
  let B := fundedSquares layout en scale names
  let H₀ := tableHessian (O := OldVertices (Kept o) (RetainedPlanePoint n) (I₀ ⊕ Moved (oldIncidence pos) o)
    (Quints n) (Triples n)) (Q := Quints n) (T := Triples n) u v'
  have coords := master_material_coordinates pos layout c name num raw hr ρ sf θ hθ hnn x β prog
  have base (i) : bilinearCoordinates β (A i) = actualRows P B i := coords.1 i
  have groups (a g) : bilinearCoordinates β (K a g) = evaluate P (H₀ a g) := coords.2 u v' a g
  have detects : DetectsRelations (actualRows P B) recv D (fun i => amp i x) v := by
    refine ⟨pulseDiagonal_pos pulse hs,?_⟩
    intro w nonzero zero
    apply det x s hs w nonzero
    exact zero_of_coordinate_relation β A (actualRows P B) base w zero
  exact rows_of_master_tests β A K layout en (old scale) (fallback scale) names recv D
    (fun i => amp i x) δ hδ C v u v' P (ordinarySlots name) distance base groups detects off short long

/-- Before the raw election fix a countable smooth library. After it,
the fitted program, the pulse, both angular families, the amplitude,
the distance matrix and the detecting code may all be chosen. The
pointwise conclusion concerns intrinsic tensors on the entire tangent
space at each material point. -/
theorem ae_program_master_independent {J : Type*} [Countable J]
    (pos : 0<n) (hn : 12 ≤ n) (hq : f+1 = (n-1).choose 2)
    (hnL : max 600 (max (inertiaSquareRootReserve 6000000000).choose
      (largeProjectedSparseRealBill 6000000000).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee 6000000000).choose ≤ n) (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i, c i ≠ 0) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (ρ : J → OldLine n → M → ℝ) (θ : J → Fin 2 → M → ℝ)
    (hρ : ∀ j a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j a)) (hθ : ∀ j a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ j a))
    (hnn : ∀ j a x, 0 ≤ θ j a x) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
        let raw := affineGlobalField atlas f₀ (coords t)
        let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        let pub := fun a g (i : Fin 2) => G (.inr (a,.inr (g,i)))
        ∀ j : J, ∀ sf, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) (ρ j) sf →
        let F := fun i => scalar layout c G (ρ j) (fun z => raw (.inr (.inl z))) (θ j)
          (fun a z => raw (.inr (.inr (a,z)))) (name i)
        ∀ (recv : Fin (f+1) → Fin 2) (amp : Fin (f+1) → M → ℝ) (pulse : Fin (f+1))
          (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V₀ : Fin (f+1) → Fin (colors n) → ℝ),
          CodeHasDistance C → DetectsScalarRows I F recv pulse amp V₀ →
          (∀ x a, θ j a x ≠ 0 → ∀ i, recv i = a → amp i x = 0) →
          ∀ x s, 0<s → ∀ δ : ℝ, δ≠0 → ∀ τ φ : Fin 2 → Fin (count n) → ℝ,
          LinearIndependent ℝ (intrinsicMasterRows (I := I) F pub recv (pulseDiagonal pulse s) (fun i => amp i x) δ C V₀ τ φ x) := by
  let lay := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  have short := ae_short_master_rank pos (by omega) hnL hnS hsize e idx u₀ v₀ atlas coords num f₀ hf b l r hl hr c hc name
    ρ θ hρ hθ hnn
  filter_upwards [short] with u hu
  intro hw
  have long (j : J) := ae_rewritten_master_M1 pos hq hsize b (num u) lay c name (ρ j) (θ j) (hρ j) (hθ j) atlas coords f₀ hf
  filter_upwards [hu hw,ae_all_iff.mpr long] with t hshort hlong
  intro raw G layout pub j sf prog F recv amp pulse C V₀ hC det hoff x s hs δ hδ τ φ
  obtain ⟨center,hx,_⟩ := atlas.covers x
  let β := materialChartBasis b hx
  have hr i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  apply master_independent_at pos layout c name (num u) raw hr (ρ j) sf (θ j) (hθ j) (hnn j)
    x β recv amp pulse C V₀ s hs δ hδ τ φ hC prog det (hoff x)
  · intro wt small coeff
    exact hshort j center x hx wt small coeff τ φ
  · intro w large out
    have excluded := hlong j x (pulseDiagonal pulse s) w large C out (fun _ _ => 1) τ φ
    simpa only [one_smul] using excluded

/-- The installed genuine cutoffs supply the disabled-receiver zero
for the whole *summed* amplitude, even with several sites on one row. -/
theorem installed_amplitude_off [CompactSpace M] (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (base : AllCoordinates n pos U V)
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (η : ℝ)
    (ins : InstalledRewrittenSites (I := I) pos name raw base ρ sf θ sw K O d ds η)
    (tubes : NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw) :
    ∀ x a, θ a x ≠ 0 → ∀ i, fundedReceiver name i = a → siteAmplitude upperSiteLabel d i x = 0 := by
  intro x a ha i hi
  unfold siteAmplitude
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : upperSiteLabel s = i
  · rw [if_pos hs]
    by_contra hd
    have receiver := installed_receiver_zero pos name raw base ρ sf θ sw K O d ds η ins tubes s x
      (subset_tsupport _ hd)
    exact ha (by simpa only [hs,hi] using receiver)
  · exact if_neg hs

#print axioms master_material_coordinates
#print axioms ae_program_master_independent
#print axioms installed_amplitude_off

end CriticalEmbedding.Coefficients.FlagStarRows

