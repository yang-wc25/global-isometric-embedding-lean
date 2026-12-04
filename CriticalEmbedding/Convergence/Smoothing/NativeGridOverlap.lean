import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-! TeX 2495–2500 and 3324–3331. Compactness selects a finite subcover
from translates of genuine native cubes. The partition's local multiplicity
is bounded by the fixed number of physical charts times the multiplicity of
one lattice, independently of the radius and the total number of translates. -/

noncomputable section
open Function Set Manifold IsManifold
open scoped Topology ContDiff BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

variable {n : ℕ} {M P : Type*} [TopologicalSpace M]

/-- Physical center of one unit native lattice translate. -/
def nativeGridCenter (o : EuclideanSpace ℝ (Fin n)) (s : {a : ℝ // 0 < a}) (m : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  o + (s : ℝ) • WithLp.toLp 2 (fun j => (m j : ℝ))

/-- The coordinate form of the actual lattice-centered native chart. -/
theorem nativeGridChart_coord (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (o : EuclideanSpace ℝ (Fin n)) (s : {a : ℝ // 0 < a}) (m : Fin n → ℤ) (x : M) (j : Fin n) :
    nativeChart e (nativeGridCenter o s m) s x j = nativeChart e o s x j - (m j : ℝ) := by
  simp only [nativeChart_apply, nativeGridCenter, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.add_apply, smul_eq_mul]
  field_simp [s.property.ne']
  ring

/-- The unit native coordinate cube in a fixed physical chart neighborhood. -/
def nativeGridWindow (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (W : Set M)
    (o : EuclideanSpace ℝ (Fin n)) (s : {a : ℝ // 0 < a}) (m : Fin n → ℤ) : Set M :=
  W ∩ {x | ∀ j, |nativeChart e (nativeGridCenter o s m) s x j| < 1}

theorem isOpen_nativeGridWindow (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {W : Set M}
    (hW : IsOpen W) (hWe : W ⊆ e.source) (o : EuclideanSpace ℝ (Fin n)) (s : {a : ℝ // 0 < a})
    (m : Fin n → ℤ) : IsOpen (nativeGridWindow e W o s m) := by
  let a := nativeChart e (nativeGridCenter o s m) s
  have hbox : IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ j, |y j| < 1} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (PiLp.continuous_apply 2 _ j).abs continuous_const
  apply (a.continuousOn.mono hWe).isOpen_inter_preimage hW hbox

theorem nativeGridWindow_cover (e : P → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (W : P → Set M) (hcover : univ ⊆ ⋃ p, W p)
    (o : P → EuclideanSpace ℝ (Fin n)) (s : {a : ℝ // 0 < a}) :
    univ ⊆ ⋃ a : P × (Fin n → ℤ), nativeGridWindow (e a.1) (W a.1) (o a.1) s a.2 := by
  intro x hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hcover hx)
  let t := nativeChart (e p) (o p) s x
  apply mem_iUnion.mpr
  refine ⟨(p,fun j => ⌊t j⌋),hp,?_⟩
  intro j
  rw [nativeGridChart_coord]
  change |t j - (⌊t j⌋ : ℝ)| < 1
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (t j)]

private theorem grid_integer_offset {t : ℝ} {m : ℤ} (h : |t-m| < 1) :
    m-⌊t⌋ ∈ Finset.Icc (0 : ℤ) 1 := by
  rcases abs_lt.mp h with ⟨h₁,h₂⟩
  have hf := Int.floor_le t
  have ht := Int.lt_floor_add_one t
  apply Finset.mem_Icc.mpr
  constructor
  · by_contra! hh
    have h' : m+1 ≤ ⌊t⌋ := by omega
    have h'' : (m : ℝ) + 1 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast h'
    linarith
  · by_contra! hh
    have h' : ⌊t⌋ + 2 ≤ m := by omega
    have h'' : (⌊t⌋ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast h'
    linarith

/-- Count actual topological partition supports, including possible boundary
points at which a weight vanishes. The active translates in each physical
chart have at most two choices in each coordinate. -/
theorem nativeGrid_partition_overlap [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [Fintype P]
    (e : P → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (W : P → Set M)
    (o : P → EuclideanSpace ℝ (Fin n)) (s : {a : ℝ // 0 < a}) (I : Finset (P × (Fin n → ℤ)))
    (π : SmoothPartitionOfUnity I 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M univ)
    (hπ : π.IsSubordinate (fun a => nativeGridWindow (e a.val.1) (W a.val.1) (o a.val.1) s a.val.2))
    (x : M) : (π.fintsupport x).card ≤ Fintype.card P * 2^n := by
  classical
  let t (p : P) (j : Fin n) := nativeChart (e p) (o p) s x j
  let shift (a : P × (Fin n → ℤ)) : P × (Fin n → ℤ) := (a.1, fun j => a.2 j - ⌊t a.1 j⌋)
  have hi : Injective shift := by
    apply Function.LeftInverse.injective (g := fun a : P × (Fin n → ℤ) => (a.1, fun j => a.2 j + ⌊t a.1 j⌋))
    rintro ⟨p,m⟩
    simp [shift]
  let box := Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) 1)
  have hsub : (π.fintsupport x).image (shift ∘ Subtype.val) ⊆ Finset.univ ×ˢ box := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    have hh := (hπ b ((π.mem_fintsupport_iff x b).mp hb)).2 j
    rw [nativeGridChart_coord] at hh
    exact grid_integer_offset hh
  calc
    _ = ((π.fintsupport x).image (shift ∘ Subtype.val)).card :=
      (Finset.card_image_of_injective _ (hi.comp Subtype.val_injective)).symm
    _ ≤ (Finset.univ ×ˢ box).card := Finset.card_le_card hsub
    _ = _ := by simp [box, Fintype.card_piFinset, Int.card_Icc]

/-- A finite subcover, genuine smooth partition, and outer cutoff buffers on
the actual translated native charts. The fixed overlap estimate holds for
every center. The common positive buffer in this statement is chosen for
this particular radius; the multiplicity bound is uniform over radii. -/
theorem exists_finite_nativeGrid_partition [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M] [Fintype P]
    (e : P → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M)
    (W : P → Set M) (hW : ∀ i, IsOpen (W i)) (hWe : ∀ i, W i ⊆ (e i).source)
    (hcover : univ ⊆ ⋃ p, W p) (o : P → EuclideanSpace ℝ (Fin n)) (s : {a : ℝ // 0 < a}) :
    ∃ (I : Finset (P × (Fin n → ℤ)))
      (π : SmoothPartitionOfUnity I 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M univ)
      (θ : I → EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ),
      let a (i : I) := nativeChart (e i.val.1) (nativeGridCenter (o i.val.1) s i.val.2) s
      (∀ i, a i ∈ maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M) ∧
      π.IsSubordinate (fun i => nativeGridWindow (e i.val.1) (W i.val.1) (o i.val.1) s i.val.2) ∧
      (∀ x, (π.fintsupport x).card ≤ Fintype.card P * 2^n) ∧ 0 < ρ ∧
      ∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ (a i).target ∧
        (∀ y, θ i y ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ tsupport (π i),
          EqOn (θ i) (fun _ => 1) (Metric.ball (a i x) ρ) := by
  classical
  let V (i : P × (Fin n → ℤ)) := nativeGridWindow (e i.1) (W i.1) (o i.1) s i.2
  have hV i : IsOpen (V i) := isOpen_nativeGridWindow _ (hW _) (hWe _) _ _ _
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover V hV (nativeGridWindow_cover e W hcover o s)
  let a (i : I) := nativeChart (e i.val.1) (nativeGridCenter (o i.val.1) s i.val.2) s
  have hcover' : univ ⊆ ⋃ i : I, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hi,hx'⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨π,θ,ρ,hπ,hρ,hθ⟩ := exists_finite_chart_buffers a (fun i : I => V i)
    (fun _ => hV _) hcover' (fun i _ hx => hWe _ hx.1)
  exact ⟨I,π,θ,ρ,fun i => nativeChart_mem_maximalAtlas (he _) _ _,hπ,
    nativeGrid_partition_overlap e W o s I π hπ,hρ,hθ⟩

#print axioms nativeGridChart_coord
#print axioms isOpen_nativeGridWindow
#print axioms nativeGridWindow_cover
#print axioms nativeGrid_partition_overlap
#print axioms exists_finite_nativeGrid_partition

end CriticalEmbedding.Convergence.Smoothing
end
