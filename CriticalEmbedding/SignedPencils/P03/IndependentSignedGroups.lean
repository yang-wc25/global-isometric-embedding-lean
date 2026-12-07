import CriticalEmbedding.SignedPencils.P03.NormalizedCubicFrames

/-! # Election of finitely many groups on a single signed sheet

After each point election, the full left kernel contributes its basis and
the chosen right pair contributes its two weak readings. Both earlier spans
are formed in the same spaces throughout the recursion.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule SignedPencilScratch
open scoped InnerProductSpace

variable {X E J : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]

/-- One point and its marks in the actual left and right kernels of the held
pencil. The cubic columns use the forms of this very left basis. -/
structure SignedGroupMark
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : J → X) (mask : J → ℝ) (r : ℕ) where
  u : X
  onSheet : u ∈ sheet
  signed : 0 < s * kernelForm W C τ u u
  leftBasis : Basis (Fin r) ℝ (leftAt W C u)
  rightPair : Fin 2 → rightAt W C u
  cubic : span ℝ (Set.range (fun j => mask j • markedCubicColumn
    (fun a => kernelForm W C (leftBasis a : C.ker)) (fun ν => (rightPair ν : X)) (β j))) = ⊤

namespace SignedGroupMark

variable {W : Submodule ℝ (LinearMap.BilinForm ℝ X)} {C : W →ₗ[ℝ] E}
    {τ : C.ker} {s : ℝ} {sheet : Set X} {β : J → X} {mask : J → ℝ} {r : ℕ}

def leftVector (v : SignedGroupMark W C τ s sheet β mask r) (a : Fin r) : C.ker :=
  (v.leftBasis a : C.ker)

def reading (v : SignedGroupMark W C τ s sheet β mask r) (hC : Function.Surjective C)
    (i : Fin 2) : Module.Dual ℝ E :=
  weakReading W C hC v.u (v.rightPair i)

end SignedGroupMark

/-- Each election is relative to the two earlier spans. Only its own new
left kernel and its two new quotient readings enter the step. -/
def SignedGroupStep
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : J → X) (mask : J → ℝ) (r G : ℕ) : Prop :=
  ∀ g : ℕ, g < G → ∀ (H : Submodule ℝ C.ker) (S : Submodule ℝ (Module.Dual ℝ E)),
    finrank ℝ H ≤ r*g → finrank ℝ S ≤ 2*g →
    ∃ v : SignedGroupMark W C τ s sheet β mask r,
      Disjoint H (leftAt W C v.u) ∧ LinearIndependent ℝ (fun i => S.mkQ (v.reading hC i))

private def splitGroupIndex {g a : ℕ} (z : Fin (g+1) × Fin a) : (Fin g × Fin a) ⊕ Fin a :=
  Fin.cases (Sum.inr z.2) (fun t => Sum.inl (t,z.2)) z.1

private theorem splitGroupIndex_injective {g a : ℕ} :
    Function.Injective (@splitGroupIndex g a) := by
  let merge : (Fin g × Fin a) ⊕ Fin a → Fin (g+1) × Fin a :=
    Sum.elim (fun z => (z.1.succ,z.2)) (fun i => (0,i))
  have h : Function.LeftInverse merge splitGroupIndex := by
    rintro ⟨t,i⟩
    refine Fin.cases ?_ (fun t => ?_) t <;> simp [merge,splitGroupIndex]
  exact h.injective

theorem prepend_group {M Y : Type*} [AddCommGroup Y] [Module ℝ Y] {g a : ℕ}
    (f : M → Fin a → Y) (v : M) (old : Fin g → M)
    (ho : LinearIndependent ℝ (fun z : Fin g × Fin a => f (old z.1) z.2))
    (hn : LinearIndependent ℝ (fun i =>
      (span ℝ (Set.range (fun z : Fin g × Fin a => f (old z.1) z.2))).mkQ (f v i))) :
    LinearIndependent ℝ (fun z : Fin (g+1) × Fin a => f (Fin.cons (α := fun _ : Fin (g+1) => M) v old z.1) z.2) := by
  let w := fun z : Fin g × Fin a => f (old z.1) z.2
  let H := span ℝ (Set.range w)
  let w' : Fin g × Fin a → H := fun z => ⟨w z,subset_span ⟨z,rfl⟩⟩
  have ho' : LinearIndependent ℝ w' := LinearIndependent.of_comp H.subtype ho
  have hsum : LinearIndependent ℝ (Sum.elim w (f v)) := ho'.sumElim_of_quotient (f v) hn
  have he : (fun z : Fin (g+1) × Fin a => f (Fin.cons (α := fun _ : Fin (g+1) => M) v old z.1) z.2) =
      (Sum.elim w (f v)) ∘ splitGroupIndex := by
    funext z
    rcases z with ⟨t,i⟩
    refine Fin.cases ?_ (fun t => ?_) t <;> simp [Function.comp_def,w,splitGroupIndex]
  rw [he]
  exact hsum.comp splitGroupIndex splitGroupIndex_injective

theorem basis_independent_mod_disjoint {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {H K : Submodule ℝ Y} {a : ℕ} (b : Basis (Fin a) ℝ K) (hd : Disjoint H K) :
    LinearIndependent ℝ (fun i => H.mkQ (b i : Y)) := by
  let F := H.mkQ.comp K.subtype
  have hker : F.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    apply Subtype.ext
    have hxH := (Submodule.Quotient.mk_eq_zero H).mp (show H.mkQ (x : Y) = 0 from hx)
    exact Submodule.disjoint_def.mp hd (x : Y) hxH x.property
  exact b.linearIndependent.map' F hker

/-- Independent tuples can be enlarged using only independence in each
of the two quotients by the preceding spans. -/
private theorem elect_group_tuples {M Y Z : Type*} [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] {r G : ℕ} (f : M → Fin r → Y) (q : M → Fin 2 → Z)
    (chooseNext : ∀ g < G, ∀ (H : Submodule ℝ Y) (S : Submodule ℝ Z),
      finrank ℝ H ≤ r*g → finrank ℝ S ≤ 2*g →
      ∃ v : M, LinearIndependent ℝ (fun i => H.mkQ (f v i)) ∧
        LinearIndependent ℝ (fun i => S.mkQ (q v i))) :
    ∀ g ≤ G, ∃ v : Fin g → M,
      LinearIndependent ℝ (fun z : Fin g × Fin r => f (v z.1) z.2) ∧
      LinearIndependent ℝ (fun z : Fin g × Fin 2 => q (v z.1) z.2) := by
  classical
  intro g
  induction g with
  | zero =>
    intro _
    exact ⟨Fin.elim0,linearIndependent_empty_type ..,linearIndependent_empty_type ..⟩
  | succ g ih =>
    intro hg
    obtain ⟨old,hl,hw⟩ := ih (Nat.le_of_succ_le hg)
    let H := span ℝ (Set.range (fun z : Fin g × Fin r => f (old z.1) z.2))
    let S := span ℝ (Set.range (fun z : Fin g × Fin 2 => q (old z.1) z.2))
    have hH : finrank ℝ H = r*g := by simpa [H,Nat.mul_comm] using finrank_span_eq_card hl
    have hS : finrank ℝ S = 2*g := by simpa [S,Nat.mul_comm] using finrank_span_eq_card hw
    obtain ⟨v,hv,hs⟩ := chooseNext g hg H S hH.le hS.le
    exact ⟨Fin.cons (α := fun _ : Fin (g+1) => M) v old,
      prepend_group f v old hl hv,prepend_group q v old hw hs⟩

/-- The two span dimensions at stage `g` equal the cardinalities of the
already independent families, so the next election is available. -/
theorem exists_independent_signed_groups
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : J → X) (mask : J → ℝ) (r G : ℕ)
    (step : SignedGroupStep W C hC τ s sheet β mask r G) :
    ∃ v : Fin G → SignedGroupMark W C τ s sheet β mask r,
      LinearIndependent ℝ (fun z : Fin G × Fin r => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin G × Fin 2 => (v z.1).reading hC z.2) := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  let M := SignedGroupMark W C τ s sheet β mask r
  let f : M → Fin r → C.ker := fun v => v.leftVector
  let q : M → Fin 2 → Module.Dual ℝ E := fun v => v.reading hC
  refine elect_group_tuples (G := G) f q ?_ G le_rfl
  intro g hg H S hH hS
  obtain ⟨v,hdis,hquot⟩ := step g hg H S hH hS
  refine ⟨v,?_,hquot⟩
  exact basis_independent_mod_disjoint (Y := C.ker) (H := H) v.leftBasis hdis

section Physical

variable {E₁ N : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [Fintype J]

/-- Normalize the actual right vectors of all elected groups in one physical
normal space. The elected left bases and their original signed points are
retained as part of the result. -/
theorem exists_normalized_independent_signed_groups
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E₁) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : J → X) (mask : J → ℝ) (r G : ℕ)
    (step : SignedGroupStep W C hC τ s sheet β mask r G)
    (B : W →ₗ[ℝ] N) (P : (u : X) → rightAt W C u →ₗ[ℝ] N)
    (he : ∀ u ∈ sheet, ∀ (b : rightAt W C u) (q : W),
      ⟪P u b,B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) u b) :
    ∃ v : Fin G → SignedGroupMark W C τ s sheet β mask r,
      LinearIndependent ℝ (fun z : Fin G × Fin r => (v z.1).leftVector z.2) ∧
      ∃ A : Fin G → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
        let b := fun g => reframe (v g).rightPair (A g)
        (∀ g, Orthonormal ℝ (P (v g).u ∘ b g)) ∧
        LinearIndependent ℝ (fun z : Fin G × Fin 2 => weakReading W C hC (v z.1).u (b z.1 z.2)) ∧
        ∀ g, span ℝ (Set.range (fun j => mask j • markedCubicColumn
          (fun a => kernelForm W C ((v g).leftVector a)) (fun ν => (b g ν : X)) (β j))) = ⊤ := by
  obtain ⟨v,hl,hw⟩ := exists_independent_signed_groups W C hC τ s sheet β mask r G step
  refine ⟨v,hl,?_⟩
  exact exists_normalized_cubic_frames W C hC (fun g => (v g).u) (fun g => (v g).rightPair)
    (fun g a => kernelForm W C ((v g).leftVector a)) β mask hw (fun g => (v g).cubic)
    B (fun g => P (v g).u) (fun g ν q => he (v g).u (v g).onSheet ((v g).rightPair ν) q)

end Physical

end CriticalEmbedding.SignedPencils.P03
