import CriticalEmbedding.Coefficients.RelativeCarrierMesh

/-! The relative horizontal contraction prepends a common lower room
without changing the underlying singular simplex. It therefore acts
on the quotient by good simplices. A generator in that quotient
satisfies the contraction identity whenever it is good or carries the
selected lower room. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution
open CategoryTheory Function Set
open SingularSubdivision.Realization SingularSubdivision.SmallChains
open NestedNormalFlags SignedSingular SupportedSingular
open TwoOpenExcision (inside)
open scoped Classical Simplicial BigOperators

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)
  {r k : ℕ}
local notation "Γ" => nodes room
local notation "gen₀" => NestedCarrierResolution.gen (𝟙 M) Γ
local notation "ready" => NestedCarrierResolution.Enabled (𝟙 M) Γ
variable (pick : Simplex M k → Option I)

private theorem cone_preserves (r : ℕ) (z : Raw room r k) (hz : z∈dropped G room r k) :
    NestedCarrierResolution.coneRaw (𝟙 M) Γ pick r z∈dropped G room (r+1) k := by
  refine map_supported (Set.ofPred fun s : Atom room r k => Good G room s) (dropped G room (r+1) k)
    (NestedCarrierResolution.coneRaw (𝟙 M) Γ pick r) ?_ z hz
  intro s hs
  change Good G room s at hs
  change NestedCarrierResolution.coneRaw (𝟙 M) Γ pick r (gen₀ s) ∈ dropped G room (r+1) k
  rw [NestedCarrierResolution.coneRaw_gen]
  unfold NestedCarrierResolution.coneValue
  cases pick s.simplex with
  | none => exact (dropped G room (r+1) k).zero_mem
  | some i =>
    by_cases h : i ≤ s.labels 0 ∧ NestedCarrierResolution.Contains (𝟙 M) Γ i s.simplex
    · simp only [dif_pos h]
      exact gen_good G room (NestedCarrierResolution.prependAtom (𝟙 M) Γ s i h.1 h.2) hs
    · simp only [dif_neg h]
      exact (dropped G room (r+1) k).zero_mem

private theorem start_preserves (z : SingularChain M k) (hz : z∈inside M G k) :
    NestedCarrierResolution.startRaw (𝟙 M) Γ pick z∈dropped G room 0 k := by
  refine map_supported (Set.ofPred fun σ : Simplex M k => range (TopCat.toSSetObjEquiv M _ σ) ⊆ G)
    (dropped G room 0 k) (NestedCarrierResolution.startRaw (𝟙 M) Γ pick) ?_ z hz
  intro σ hs
  change range (TopCat.toSSetObjEquiv M _ σ) ⊆ G at hs
  change NestedCarrierResolution.startRaw (𝟙 M) Γ pick (atom σ) ∈ dropped G room 0 k
  rw [NestedCarrierResolution.startRaw_atom]
  unfold NestedCarrierResolution.startValue
  cases pick σ with
  | none => exact (dropped G room 0 k).zero_mem
  | some i =>
    by_cases h : NestedCarrierResolution.Contains (𝟙 M) Γ i σ
    · simp only [dif_pos h]
      exact gen_good G room (NestedCarrierResolution.vertexAtom (𝟙 M) Γ i σ h) hs
    · simp only [dif_neg h]
      exact (dropped G room 0 k).zero_mem

def cone (r : ℕ) : Group G room r k →ₗ[ℤ] Group G room (r+1) k :=
  (dropped G room r k).mapQ (dropped G room (r+1) k) (NestedCarrierResolution.coneRaw (𝟙 M) Γ pick r)
    (cone_preserves G room pick r)

def start : RelativeSmallChains.FullGroup G k →ₗ[ℤ] Group G room 0 k :=
  (inside M G k).mapQ (dropped G room 0 k) (NestedCarrierResolution.startRaw (𝟙 M) Γ pick)
    (start_preserves G room pick)

private theorem relative_identity (r : ℕ) (D : Group G room r k →ₗ[ℤ] Group G room r k)
    (z : Raw room r k) (test : ∀ s∈z.support,Good G room s ∨ D (project G room r k (gen₀ s))=project G room r k (gen₀ s)) :
    D (project G room r k z)=project G room r k z := by
  let f := (D-LinearMap.id).comp (project G room r k)
  have hz : z∈f.ker := by
    refine map_supported (↑z.support : Set (Atom room r k)) f.ker LinearMap.id ?_ z (Finsupp.mem_supported_support ℤ z)
    intro s hs
    change D (project G room r k (gen₀ s))-project G room r k (gen₀ s)=0
    rcases test s hs with good|eq
    · have zero : project G room r k (gen₀ s)=0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (gen_good G room _ good)
      rw [zero,map_zero,sub_self]
    · exact sub_eq_zero.mpr eq
  change D (project G room r k z) - project G room r k z = 0 at hz
  exact sub_eq_zero.mp hz

theorem cone_boundary (z : Raw room (r+1) k) (test : ∀ s∈z.support,Good G room s ∨ ready pick s) :
    let q := project G room (r+1) k z
    horizontal G room (r+1) k (cone G room pick (r+1) q)+cone G room pick r (horizontal G room r k q)=q := by
  let D := (horizontal G room (r+1) k).comp (cone G room pick (r+1))+
    (cone G room pick r).comp (horizontal G room r k)
  apply relative_identity G room (r+1) D z
  intro s hs
  refine (test s hs).imp id ?_
  intro enabled
  exact ((project G room (r+1) k).map_add _ _).symm.trans
    (congrArg (project G room (r+1) k) (NestedCarrierResolution.cone_boundary_gen (𝟙 M) Γ pick s enabled))

theorem cone_vertex (z : Raw room 0 k) (test : ∀ s∈z.support,Good G room s ∨ ready pick s) :
    let q := project G room 0 k z
    horizontal G room 0 k (cone G room pick 0 q)+start G room pick (forget G room k q)=q := by
  let D := (horizontal G room 0 k).comp (cone G room pick 0)+(start G room pick).comp (forget G room k)
  apply relative_identity G room 0 D z
  intro s hs
  refine (test s hs).imp id ?_
  intro enabled
  exact ((project G room 0 k).map_add _ _).symm.trans
    (congrArg (project G room 0 k) (NestedCarrierResolution.cone_boundary_vertex (𝟙 M) Γ pick s enabled))

theorem subdivide_horizontal (m r k : ℕ) (q : Group G room (r+1) k) :
    horizontal G room r k (subdivide G room m (r+1) k q)=subdivide G room m r k (horizontal G room r k q) :=
  horizontal_operator G room (fun Y => refineChain Y m k)
    (fun _ _ _ hz => TwoOpenExcision.refine_inside m hz) (fun f z => push_refine f m k z) r q

theorem subdivide_forget (m k : ℕ) (q : Group G room 0 k) :
    forget G room k (subdivide G room m 0 k q)=subdivideFull G m k (forget G room k q) :=
  forget_operator G room (fun Y => refineChain Y m k)
    (fun _ _ _ hz => TwoOpenExcision.refine_inside m hz) (fun f z => push_refine f m k z) q

variable [T2Space M] (openG : IsOpen G) (lower : BadLower G room)

include openG lower in
theorem refined_horizontal_filling (q : Group G room (r+1) k) (cycle : horizontal G room r k q=0) :
    ∃ N : ℕ,∀ m≥N,∃ y,horizontal G room (r+1) k y=subdivide G room m (r+1) k q := by
  obtain ⟨z,rfl⟩ := project_surjective G room (r+1) k q
  obtain ⟨pick₁,N,readyAt⟩ := refined_ready G room openG lower z
  refine ⟨N,?_⟩
  intro m hm
  let q := subdivide G room m (r+1) k (project G room (r+1) k z)
  have van : horizontal G room r k q=0 := by
    dsimp only [q]
    rw [subdivide_horizontal,cycle,map_zero]
  have eq := cone_boundary G room pick₁ _ (readyAt m hm)
  change horizontal G room (r+1) k (cone G room pick₁ (r+1) q)+cone G room pick₁ r (horizontal G room r k q)=q at eq
  exact ⟨cone G room pick₁ (r+1) q,by simpa only [van,map_zero,add_zero] using eq⟩

include openG lower in
theorem refined_kernel_filling (q : Group G room 0 k) (cycle : forget G room k q=0) :
    ∃ N : ℕ,∀ m≥N,∃ y,horizontal G room 0 k y=subdivide G room m 0 k q := by
  obtain ⟨z,rfl⟩ := project_surjective G room 0 k q
  obtain ⟨pick₁,N,readyAt⟩ := refined_ready G room openG lower z
  refine ⟨N,?_⟩
  intro m hm
  let q := subdivide G room m 0 k (project G room 0 k z)
  have van : forget G room k q=0 := by
    dsimp only [q]
    rw [subdivide_forget,cycle,map_zero]
  have eq := cone_vertex G room pick₁ _ (readyAt m hm)
  change horizontal G room 0 k (cone G room pick₁ 0 q)+start G room pick₁ (forget G room k q)=q at eq
  exact ⟨cone G room pick₁ 0 q,by simpa only [van,map_zero,add_zero] using eq⟩

#print axioms cone_boundary
#print axioms cone_vertex
#print axioms subdivide_horizontal
#print axioms subdivide_forget
#print axioms refined_horizontal_filling
#print axioms refined_kernel_filling

end CriticalEmbedding.Coefficients.RelativeCarrierResolution
