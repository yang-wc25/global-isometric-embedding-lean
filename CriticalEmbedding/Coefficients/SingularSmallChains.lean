import CriticalEmbedding.Coefficients.SingularSubdivisionRealization

/-!
# Small integral singular chains and fillings

The recursively oriented cone subdivision has descending flags of faces.
Regardless of cancellations, the vertices of each surviving simplex
share a barycentric coordinate of weight at least 1/(d+1). This proves
the required contraction for the signed chain itself. A common depth
subdivides any finite chain into cover members, and the subdivision
homotopy supplies fillings in the same small-chain subcomplex.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SingularSubdivision.SmallChains

open AffineChains Realization Convexity Set Metric CategoryTheory Opposite
open scoped Simplicial Classical Topology BigOperators

variable {d k : ℕ}

def supported {A : Type*} (S : Set A) : Submodule ℤ (A →₀ ℤ) := Finsupp.supported ℤ ℤ S

theorem map_supported {A M : Type*} [AddCommGroup M] (S : Set A) (T : Submodule ℤ M)
    (L : (A →₀ ℤ) →ₗ[ℤ] M) (h : ∀ a∈S,L (Finsupp.single a 1)∈T)
    (c : A →₀ ℤ) (hc : c∈supported S) : L c∈T := by
  have H : supported S≤T.comap L := by
    rw [supported,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨a,ha,rfl⟩
    exact h a ha
  exact H hc

def common (d : ℕ) : Set (Vertices d) :=
  {v | ∃ p : Vertex d,∀ j,fraction d≤(v j).weights p}

def faceIn (i : Fin (d+2)) (x : Domain d) : Domain (d+1) := x.map i.succAbove

theorem faceIn_centers (i : Fin (d+2)) (n : ℕ) (v : Tuple (Domain d) (n+1)) :
    faceIn i (barycenters d n v)=barycenters (d+1) n (faceIn i ∘ v) := by
  exact map_iConvexComb _ v

theorem fraction_antitone_step (d : ℕ) : fraction (d+1)≤fraction d := by
  unfold fraction
  apply inv_anti₀ (by positivity)
  push_cast
  linarith

theorem common_prepend (i : Fin (d+2)) (v : Vertices d) (hv : v∈common d) :
    Fin.cons (α := fun _ => Domain (d+1)) (barycenters (d+1) (d+1) standard) (faceIn i ∘ v)∈common (d+1) := by
  obtain ⟨p,hp⟩ := hv
  refine ⟨i.succAbove p,?_⟩
  intro j
  refine Fin.cases ?_ (fun a => ?_) j
  · have h : barycenters (d+1) (d+1) standard=StdSimplex.barycenter :=
      StdSimplex.iConvexComb_single _
    rw [Fin.cons_zero,h,StdSimplex.weights_barycenter_apply,Fintype.card_fin]
    norm_num [fraction,Nat.cast_add,add_assoc]
  · change fraction (d+1)≤((v a).map i.succAbove).weights (i.succAbove p)
    rw [StdSimplex.weights_map,Finsupp.mapDomain_apply_of_injective i.succAbove_right_injective]
    exact (fraction_antitone_step d).trans (hp a)

theorem face_standard (i : Fin (d+2)) :
    generator (face (standard (d := d+1)) i)=push (faceIn i) (d+1) (generator standard) := by
  rw [push_generator]
  apply congrArg generator
  funext j
  exact (StdSimplex.map_single j i.succAbove).symm

/-- Every surviving summand of the signed subdivision shares an actual
old vertex. In each coned face the common vertex is inherited from
that face, while the new first vertex is the whole barycenter. -/
theorem subdivided_standard_common (d : ℕ) :
    subdivide (barycenters d) (d+1) (generator standard)∈supported (common d) := by
  induction d with
  | zero =>
    intro v _
    refine ⟨0,?_⟩
    intro j
    have h := (v j).total_of_fintype
    rw [Fin.sum_univ_one] at h
    simp [fraction,h]
  | succ d ih =>
    rw [subdivide_generator,boundary_generator]
    simp only [map_sum,map_smul]
    refine (supported (common (d+1))).sum_mem fun i _ => (supported (common (d+1))).smul_mem _ ?_
    rw [face_standard,← push_subdivide (barycenters d) (barycenters (d+1)) (faceIn i) (faceIn_centers i)]
    refine map_supported (common d) (supported (common (d+1)))
      ((cone (d+1) (barycenters (d+1) (d+1) standard)).comp (push (faceIn i) (d+1))) ?_ _ ih
    intro v hv
    change cone (d+1) _ (push (faceIn i) (d+1) (generator v))∈_
    rw [push_generator,cone_generator]
    exact Finsupp.single_mem_supported ℤ 1 (common_prepend i v hv)

def boxed (d : ℕ) (w : ℝ) : Set (Vertices d) := {v | ∃ l,Box v l w}

theorem evaluate_common_box (v p : Vertices d) (l : Vertex d → ℝ) (w : ℝ)
    (hv : Box v l w) (hp : p∈common d) : evaluate v ∘ p∈boxed d (shrink d*w) := by
  obtain ⟨j,hj⟩ := hp
  refine ⟨fun i => fraction d*(v j).weights i+shrink d*l i,?_⟩
  intro a i
  have H := reserve_share (p a) j (hj a) (fun k => (v k).weights i) (l i) (l i+w) (fun k => hv k i)
  change _≤(blend v (p a)).weights i ∧ (blend v (p a)).weights i≤_
  rw [blend_weight]
  exact ⟨H.1,H.2.trans_eq (by ring)⟩

theorem subdivided_box (v : Vertices d) (w : ℝ) (hv : v∈boxed d w) :
    subdivide (barycenters d) (d+1) (generator v)∈supported (boxed d (shrink d*w)) := by
  obtain ⟨l,hl⟩ := hv
  rw [← push_standard v,← push_subdivide _ _ _ (evaluate_centers v)]
  refine map_supported (common d) (supported (boxed d _)) (push (evaluate v) (d+1))
    ?_ _ (subdivided_standard_common d)
  intro p hp
  change push (evaluate v) (d+1) (generator p)∈_
  rw [push_generator]
  exact Finsupp.single_mem_supported ℤ 1 (evaluate_common_box v p l w hl hp)

theorem iterated_standard_box (d r : ℕ) :
    iter (barycenters d) r (d+1) (generator standard)∈supported (boxed d (shrink d^r)) := by
  induction r with
  | zero =>
    change generator (standard (d := d))∈supported (boxed d (shrink d^0))
    rw [pow_zero]
    exact Finsupp.single_mem_supported ℤ 1 ⟨_,standard_box⟩
  | succ r ih =>
    change subdivide (barycenters d) (d+1) (iter (barycenters d) r (d+1) (generator standard))∈_
    refine map_supported (boxed d (shrink d^r)) _ _ ?_ _ ih
    intro v hv
    simpa only [pow_succ',generator] using subdivided_box v (shrink d^r) hv

theorem boxed_diameter (v : Vertices d) (w : ℝ) (hw : 0≤w) (hv : v∈boxed d w) (x y : Domain d) :
    dist (coordinates (evaluate v x)) (coordinates (evaluate v y))≤w := by
  obtain ⟨l,hl⟩ := hv
  apply (dist_pi_le_iff hw).mpr
  intro i
  have hx := blend_box _ _ _ hl x i
  have hy := blend_box _ _ _ hl y i
  rw [Real.dist_eq,abs_le]
  change -w≤(blend v x).weights i-(blend v y).weights i ∧ (blend v x).weights i-(blend v y).weights i≤w
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

/-- One depth works for all surviving generators of this singular
simplex, with no restriction on its continuous map into the target. -/
theorem eventually_small_boxes {J : Type*} (X : TopCat) (U : J → Set X) (hU : ∀ j,IsOpen (U j))
    (cover : ∀ x,∃ j,x∈U j) (σ : Simplex X d) :
    ∃ N : ℕ,∀ r,N≤r → ∀ v∈boxed d (shrink d^r),∃ j,
      range (TopCat.toSSetObjEquiv X _ (reparam X σ v))⊆U j := by
  let f := TopCat.toSSetObjEquiv X _ σ
  let enc := coordinates (d := d)
  have emb := coordinates_embedding (d := d)
  choose O hopen hO using fun j => emb.isInducing.isOpen_iff.mp ((hU j).preimage f.continuous)
  have cov : range enc⊆⋃ j,O j := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj⟩ := cover (f x)
    refine mem_iUnion.mpr ⟨j,?_⟩
    change x∈coordinates ⁻¹' O j
    rw [hO]
    exact hj
  obtain ⟨δ,hδ,sm⟩ := lebesgue_number_lemma_of_metric (isCompact_range emb.continuous) hopen cov
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hδ (shrink_lt_one d)
  refine ⟨N,?_⟩
  intro r hr v hv
  let y := evaluate v (.single 0)
  obtain ⟨j,hj⟩ := sm (enc y) ⟨y,rfl⟩
  refine ⟨j,?_⟩
  rw [reparam_map]
  rintro _ ⟨x,rfl⟩
  change evaluate v x∈f ⁻¹' U j
  rw [← hO j]
  apply hj
  exact lt_of_le_of_lt (boxed_diameter _ _ (pow_nonneg (shrink_nonneg d) _) hv x (.single 0))
    ((pow_le_pow_of_le_one (shrink_nonneg d) (shrink_lt_one d).le hr).trans_lt hN)

/-- Iterated subdivision on the genuine integral singular chains. -/
def refineChain (X : TopCat) (r k : ℕ) : SingularChain X k →ₗ[ℤ] SingularChain X k :=
  Nat.rec LinearMap.id (fun _ f => (subdivision X k).comp f) r

def deformation (X : TopCat) (r k : ℕ) : SingularChain X k →ₗ[ℤ] SingularChain X (k+1) :=
  Nat.rec 0 (fun j h => (homotopy X k).comp (refineChain X j k)+h) r

theorem refineChain_step (X : TopCat) (r k : ℕ) :
    refineChain X (r+1) k=(subdivision X k).comp (refineChain X r k) := rfl

theorem deformation_step (X : TopCat) (r k : ℕ) :
    deformation X (r+1) k=(homotopy X k).comp (refineChain X r k)+deformation X r k := rfl

theorem refineChain_read (X : TopCat) (σ : Simplex X d) (r k : ℕ) (c : Chain (Domain d) (k+1)) :
    refineChain X r k (read X σ k c)=read X σ k (iter (barycenters d) r (k+1) c) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [refineChain_step,iter,LinearMap.comp_apply,ih,subdivision_read]

theorem refineChain_boundary (X : TopCat) (r k : ℕ) (c : SingularChain X (k+1)) :
    differential X k (refineChain X r (k+1) c)=refineChain X r k (differential X k c) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [refineChain_step,LinearMap.comp_apply,subdivision_is_chain_map,ih]

theorem refineChain_small {J : Type*} (X : TopCat) (U : J → Set X) (r k : ℕ) (c : SingularChain X k)
    (hc : c∈small X U k) : refineChain X r k c∈small X U k := by
  induction r with
  | zero => exact hc
  | succ r ih => exact subdivision_small X U _ ih

theorem deformation_small {J : Type*} (X : TopCat) (U : J → Set X) (r k : ℕ) (c : SingularChain X k)
    (hc : c∈small X U k) : deformation X r k c∈small X U (k+1) := by
  induction r with
  | zero => exact (small X U (k+1)).zero_mem
  | succ r ih => exact (small X U (k+1)).add_mem (homotopy_small X U _ (refineChain_small X U r k c hc)) ih

theorem deformation_zero (X : TopCat) (r : ℕ) (c : SingularChain X 0) :
    differential X 0 (deformation X r 0 c)=c-refineChain X r 0 c := by
  induction r with
  | zero => simp [deformation,refineChain]
  | succ r ih =>
    simp only [deformation_step,refineChain_step,LinearMap.add_apply,LinearMap.comp_apply,map_add,homotopy_at_zero,ih]
    abel

theorem deformation_succ (X : TopCat) (r k : ℕ) (c : SingularChain X (k+1)) :
    differential X (k+1) (deformation X r (k+1) c)+deformation X r k (differential X k c)=
      c-refineChain X r (k+1) c := by
  induction r with
  | zero => simp [deformation,refineChain]
  | succ r ih =>
    simp only [deformation_step,refineChain_step,LinearMap.add_apply,LinearMap.comp_apply,map_add]
    rw [← refineChain_boundary]
    calc
      _ = (differential X (k+1) (homotopy X (k+1) (refineChain X r (k+1) c))+
          homotopy X k (differential X k (refineChain X r (k+1) c)))+
          (differential X (k+1) (deformation X r (k+1) c)+deformation X r k (differential X k c)) := by abel
      _ = _ := by rw [homotopy_at_succ,ih]; abel

theorem small_at_common_depth {J : Type*} (X : TopCat) (U : J → Set X) (hU : ∀ j,IsOpen (U j))
    (cover : ∀ x,∃ j,x∈U j) (c : SingularChain X d) :
    ∃ N : ℕ,∀ r,N≤r → refineChain X r d c∈small X U d := by
  choose depth hd using fun σ : c.support => eventually_small_boxes X U hU cover σ.val
  let N := Finset.univ.sup depth
  refine ⟨N,?_⟩
  intro r hr
  refine map_supported (↑c.support : Set (Simplex X d)) (small X U d)
    (refineChain X r d) ?_ c (Finsupp.mem_supported_support ℤ c)
  intro σ hσ
  change refineChain X r d (atom σ)∈_
  rw [← read_standard X σ,refineChain_read]
  refine map_supported (boxed d (shrink d^r)) (small X U d) (read X σ d) ?_ _ (iterated_standard_box d r)
  intro v hv
  have hN : depth ⟨σ,hσ⟩≤N := Finset.le_sup (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := hd ⟨σ,hσ⟩ r (hN.trans hr) v hv
  change read X σ d (generator v)∈_
  rw [read_generator]
  exact atom_small X U _ j hj

theorem small_cycle_representative {J : Type*} (X : TopCat) (U : J → Set X) (hU : ∀ j,IsOpen (U j))
    (cover : ∀ x,∃ j,x∈U j) (c : SingularChain X (k+1)) (hc : differential X k c=0) :
    ∃ s∈small X U (k+1),differential X k s=0 ∧ ∃ b : SingularChain X (k+2),differential X (k+1) b=c-s := by
  obtain ⟨N,hN⟩ := small_at_common_depth X U hU cover c
  refine ⟨refineChain X N (k+1) c,hN N le_rfl,?_,deformation X N (k+1) c,?_⟩
  · rw [refineChain_boundary,hc,map_zero]
  · simpa only [hc,map_zero,add_zero] using deformation_succ X N k c

theorem small_zero_representative {J : Type*} (X : TopCat) (U : J → Set X) (hU : ∀ j,IsOpen (U j))
    (cover : ∀ x,∃ j,x∈U j) (c : SingularChain X 0) :
    ∃ s∈small X U 0,∃ b : SingularChain X 1,differential X 0 b=c-s := by
  obtain ⟨N,hN⟩ := small_at_common_depth X U hU cover c
  exact ⟨_,hN N le_rfl,_,deformation_zero X N c⟩

/-- A small boundary admits a small filling in its original dimension,
even if the available filling used simplices that crossed the cover. -/
theorem small_filling {J : Type*} (X : TopCat) (U : J → Set X) (hU : ∀ j,IsOpen (U j))
    (cover : ∀ x,∃ j,x∈U j) (b : SingularChain X (k+1))
    (hb : differential X k b∈small X U k) :
    ∃ a∈small X U (k+1),differential X k a=differential X k b := by
  obtain ⟨N,hN⟩ := small_at_common_depth X U hU cover b
  refine ⟨refineChain X N (k+1) b+deformation X N k (differential X k b),
    (small X U (k+1)).add_mem (hN N le_rfl) (deformation_small X U N k _ hb),?_⟩
  have h : differential X k (deformation X N k (differential X k b))=
      differential X k b-refineChain X N k (differential X k b) := by
    cases k with
    | zero => exact deformation_zero X N _
    | succ n => simpa only [differential_squared,map_zero,add_zero] using
        deformation_succ X N n (differential X (n+1) b)
  rw [map_add,refineChain_boundary,h]
  abel

#print axioms subdivided_standard_common
#print axioms small_at_common_depth
#print axioms small_cycle_representative
#print axioms small_filling

end CriticalEmbedding.Coefficients.SingularSubdivision.SmallChains
