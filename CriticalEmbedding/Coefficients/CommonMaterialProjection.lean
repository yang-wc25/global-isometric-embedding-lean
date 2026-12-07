import CriticalEmbedding.Coefficients.ComplexRectangularRank
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# One finite common material projection on all basic registers

A projection is an actual matrix of small nonnegative integers. Its
selected minors may differ on the individual registers, while the
projection itself is shared. The product of the minor polynomials is
nonzero and has degree at most the number of registers times the target
dimension. The Schwartz--Zippel bound supplies the finite grid.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Module MeasureTheory Continuation Fintype
open scoped BigOperators Classical ContDiff Topology

section Pivots

variable {K M N : Type*} [Field K] [Fintype M] [Fintype N] {k : ℕ}

/-- A rectangular minor of any size below the attained rank, with its
own row and column names retained. -/
theorem existsRectangularMinorOfLE (A : Matrix M N K) (hk : k ≤ A.rank) :
    ∃ (i : Fin k ↪ M) (j : Fin k ↪ N), (A.submatrix i j).det ≠ 0 := by
  classical
  have basis := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  rw [← A.rank_eq_finrank_span_cols] at basis
  obtain ⟨b,hb,_,hli⟩ := basis
  let w := Fin.castLEEmb hk
  let named (t : Fin k) := (hb (w t)).choose
  have hn (t : Fin k) : A.col (named t) = b (w t) := (hb (w t)).choose_spec
  let j : Fin k ↪ N :=
    ⟨named, fun {x y} h => w.injective (hli.injective ((hn x).symm.trans ((congrArg A.col h).trans (hn y))))⟩
  let B := A.submatrix id j
  have hcols : B.col = b ∘ w := funext hn
  have hliB : LinearIndependent K B.col := hcols.symm ▸ hli.comp w w.injective
  have hB : B.rank = k := by
    change Module.finrank K (LinearMap.range B.mulVecLin) = k
    rw [LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_iff.mpr hliB),Module.finrank_fin_fun]
  obtain ⟨i,l,hminor⟩ : ∃ (i : Fin k ↪ M) (l : Fin k ↪ Fin k), (B.submatrix i l).det ≠ 0 := by
    let good (t : ℕ) := ∃ (i : Fin t ↪ M) (l : Fin t ↪ Fin k), (B.submatrix i l).det ≠ 0
    have atRank : good B.rank := existsInvertibleRectangularPivot B
    exact (congrArg good hB).mp atRank
  let P := A.submatrix i j
  have hP : P.rank = k := by
    refine le_antisymm P.rank_le_width ?_
    have h := Matrix.rank_of_det_ne_zero hminor
    rw [Fintype.card_fin] at h
    exact h.symm.le.trans (P.rank_submatrix_le id l)
  refine ⟨i,j,?_⟩
  exact ((Matrix.isUnit_iff_isUnit_det P).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hP)))).ne_zero

end Pivots

section FiniteGrid

variable {K : Type*} [Field K] [CharZero K] {b m a k : ℕ}

/-- A grid of strictly more elements than the total degree contains an
actual nonzero value. This handles zero variables and constant minors. -/
theorem exists_gridNonzero (p : MvPolynomial (Fin m) K) (hp : p ≠ 0) (S : Finset K)
    (hS : p.totalDegree < S.card) :
    ∃ x ∈ Fintype.piFinset (fun _ : Fin m => S), MvPolynomial.eval x p ≠ 0 := by
  classical
  by_contra! h
  let G := Fintype.piFinset (fun _ : Fin m => S)
  have he : G.filter (fun x => MvPolynomial.eval x p = 0) = G := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.left, fun hx => ⟨hx,h x hx⟩⟩
  have hcard : G.card = S.card^m := by simp [G]
  have hz := MvPolynomial.schwartz_zippel_totalDegree hp S
  change ((G.filter (fun x => MvPolynomial.eval x p = 0)).card : ℚ≥0) /
    (S.card : ℚ≥0)^m ≤ (p.totalDegree : ℚ≥0)/(S.card : ℚ≥0) at hz
  have hpos : 0 < (S.card : ℚ≥0) := by exact_mod_cast (by omega : 0 < S.card)
  rw [he,hcard,Nat.cast_pow,div_self (pow_ne_zero _ hpos.ne')] at hz
  exact (not_lt_of_ge hz) ((div_lt_one hpos).mpr (by exact_mod_cast hS))

private def symbolicProjection (idx : Fin k × Fin a ≃ Fin m) :
    Matrix (Fin k) (Fin a) (MvPolynomial (Fin m) K) :=
  fun i j => MvPolynomial.X (idx (i,j))

private def projectedMinorPolynomial {t : ℕ} (idx : Fin k × Fin a ≃ Fin m)
    (A : Matrix (Fin a) (Fin t) K) (j : Fin k ↪ Fin t) : MvPolynomial (Fin m) K :=
  (symbolicProjection idx * (A.submatrix id j).map MvPolynomial.C).det

private theorem eval_projectedMinorPolynomial {t : ℕ} (idx : Fin k × Fin a ≃ Fin m)
    (A : Matrix (Fin a) (Fin t) K) (j : Fin k ↪ Fin t) (s : Fin m → K) :
    MvPolynomial.eval s (projectedMinorPolynomial idx A j) =
      ((Matrix.of fun u v => s (idx (u,v))) * A.submatrix id j).det := by
  rw [projectedMinorPolynomial,RingHom.map_det]
  apply congrArg Matrix.det
  ext u v
  change MvPolynomial.eval s (∑ l : Fin a, MvPolynomial.X (idx (u,l)) * MvPolynomial.C (A l (j v))) = _
  simp [Matrix.mul_apply,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]

private theorem degree_projectedMinorPolynomial {t : ℕ} (idx : Fin k × Fin a ≃ Fin m)
    (A : Matrix (Fin a) (Fin t) K) (j : Fin k ↪ Fin t) :
    (projectedMinorPolynomial idx A j).totalDegree ≤ k := by
  let C := symbolicProjection idx * (A.submatrix id j).map MvPolynomial.C
  have hentry (u v : Fin k) : (C u v).totalDegree ≤ 1 := by
    change (∑ l : Fin a, MvPolynomial.X (idx (u,l)) * MvPolynomial.C (A l (j v))).totalDegree ≤ 1
    apply MvPolynomial.totalDegree_finsetSum_le
    intro l _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_C])
  change C.det.totalDegree ≤ k
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  have hsign : ((↑(↑σ.sign : ℤ) : MvPolynomial (Fin m) K)).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial (Fin m) K)]
    exact MvPolynomial.totalDegree_C _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [hsign,zero_add]
  apply (MvPolynomial.totalDegree_finsetProd Finset.univ (fun i => C (σ i) i)).trans
  calc
    (∑ i : Fin k, (C (σ i) i).totalDegree) ≤ ∑ _i : Fin k, 1 :=
      Finset.sum_le_sum fun i _ => hentry (σ i) i
    _ = k := by simp

private def rowCoordinateSelector (i : Fin k ↪ Fin a) : Matrix (Fin k) (Fin a) K :=
  fun s t => if t = i s then 1 else 0

private theorem rowCoordinateSelector_mul {t : ℕ} (i : Fin k ↪ Fin a)
    (A : Matrix (Fin a) (Fin t) K) :
    rowCoordinateSelector i * A = A.submatrix i id := by
  ext s b
  simp [rowCoordinateSelector,Matrix.mul_apply]

/-- One common projection makes every selected register onto. Its
entries belong to the finite grid from zero to b*k and are genuine
ordinary integers, also for complex material planes. -/
theorem exists_commonIntegerGridProjection (width : Fin b → ℕ)
    (A : (j : Fin b) → Matrix (Fin a) (Fin (width j)) K) (hA : ∀ j, k ≤ (A j).rank) :
    ∃ Q : Matrix (Fin k) (Fin a) (Fin (b*k+1)), ∀ j : Fin b,
      ∃ e : Fin k ↪ Fin (width j),
        ((Matrix.of fun u v => ((Q u v).val : K)) * (A j).submatrix id e).det ≠ 0 := by
  classical
  let idx := Fintype.equivFin (Fin k × Fin a)
  choose rows cols hminor using fun j : Fin b => existsRectangularMinorOfLE (A j) (hA j)
  let P (j : Fin b) := projectedMinorPolynomial idx (A j) (cols j)
  have hP (j : Fin b) : P j ≠ 0 := by
    let x : Fin (Fintype.card (Fin k × Fin a)) → K :=
      fun t => rowCoordinateSelector (rows j) (idx.symm t).1 (idx.symm t).2
    have he : (Matrix.of fun u v => x (idx (u,v))) = rowCoordinateSelector (rows j) := by
      ext u v
      simp [x]
    intro hh
    have hzero := congrArg (MvPolynomial.eval x) hh
    change MvPolynomial.eval x (projectedMinorPolynomial idx (A j) (cols j)) = _ at hzero
    rw [eval_projectedMinorPolynomial,he,rowCoordinateSelector_mul,map_zero] at hzero
    exact hminor j hzero
  let T := ∏ j : Fin b, P j
  have hT : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hP j
  have hdeg : T.totalDegree ≤ b*k := by
    apply (MvPolynomial.totalDegree_finsetProd Finset.univ P).trans
    calc
      (∑ j : Fin b, (P j).totalDegree) ≤ ∑ _j : Fin b, k :=
        Finset.sum_le_sum fun j _ => degree_projectedMinorPolynomial idx (A j) (cols j)
      _ = b*k := by simp
  let cast : ℕ ↪ K := ⟨fun t => (t : K),Nat.cast_injective⟩
  let grid := (Finset.range (b*k+1)).map cast
  have hcard : grid.card = b*k+1 := by simp [grid]
  obtain ⟨x,hx,hxT⟩ := exists_gridNonzero T hT grid (by omega)
  have hxgrid (i : Fin (Fintype.card (Fin k × Fin a))) : x i ∈ grid := (Fintype.mem_piFinset.mp hx) i
  choose z hz using fun i => Finset.mem_map.mp (hxgrid i)
  let Q := Matrix.of fun u v => (⟨z (idx (u,v)),Finset.mem_range.mp (hz (idx (u,v))).1⟩ : Fin (b*k+1))
  have hQ : (Matrix.of fun u v => ((Q u v).val : K)) = Matrix.of (fun u v => x (idx (u,v))) := by
    ext u v
    exact (hz (idx (u,v))).2
  refine ⟨Q,?_⟩
  intro j
  refine ⟨cols j,?_⟩
  rw [hQ,← eval_projectedMinorPolynomial]
  intro hh
  apply hxT
  rw [show T = ∏ j : Fin b, P j from rfl, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hh

end FiniteGrid

section AllPlanes

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Any nonzero real pivot stays nonzero on complexification. -/
theorem realMatrixRank_le_complexRank (A : Matrix I J ℝ) :
    A.rank ≤ (A.map (algebraMap ℝ ℂ)).rank := by
  classical
  let φ := algebraMap ℝ ℂ
  obtain ⟨i,j,hp⟩ := existsRectangularMinorOfLE A le_rfl
  have he : ((A.map φ).submatrix i j).det = φ (A.submatrix i j).det := (φ.map_det (A.submatrix i j)).symm
  have hnon : ((A.map φ).submatrix i j).det ≠ 0 := by
    rw [he]
    exact (map_ne_zero φ).mpr hp
  have h := Matrix.rank_of_det_ne_zero hnon
  rw [Fintype.card_fin] at h
  exact h.symm.le.trans ((A.map φ).rank_submatrix_le i j)

/-- One full-material near-full register buys every complex codimension
one or two plane for that register. The material plane may vary in
response to all the data. -/
theorem allMaterialPlanes_registerRank {n a ℓ : ℕ} (A : Matrix (Fin n) (Fin ℓ) ℝ)
    (hA : ℓ-1 ≤ A.rank) (H : Matrix (Fin a) (Fin n) ℂ) (hH : H.rank = a) (ha : n-2 ≤ a) :
    ℓ-3 ≤ (H * A.map (algebraMap ℝ ℂ)).rank := by
  have hc := realMatrixRank_le_complexRank A
  have h := Matrix.rank_mul_ge H (A.map (algebraMap ℝ ℂ))
  rw [hH,Fintype.card_fin] at h
  omega

/-- All registers use the same integer projection on that plane. Its
entries range over a finite library independent of the plane, the
material point, or the elected scalar perturbation. -/
theorem allMaterialPlanes_commonProjection {n a ℓ b : ℕ}
    (A : Fin b → Matrix (Fin n) (Fin ℓ) ℝ) (hA : ∀ j, ℓ-1 ≤ (A j).rank)
    (H : Matrix (Fin a) (Fin n) ℂ) (hH : H.rank = a) (ha : n-2 ≤ a) (hℓ : 6 ≤ ℓ) :
    ∃ Q : Matrix (Fin (ℓ/2)) (Fin a) (Fin (b*(ℓ/2)+1)), ∀ j : Fin b,
      let L := Matrix.of fun s t => ((Q s t).val : ℂ)
      (L * (H * (A j).map (algebraMap ℝ ℂ))).rank = ℓ/2 := by
  let F := fun j => H * (A j).map (algebraMap ℝ ℂ)
  have hs (j : Fin b) : ℓ/2 ≤ (F j).rank :=
    (show ℓ/2 ≤ ℓ-3 by omega).trans (allMaterialPlanes_registerRank (A j) (hA j) H hH ha)
  obtain ⟨Q,hQ⟩ := exists_commonIntegerGridProjection (fun _ : Fin b => ℓ) F hs
  refine ⟨Q,?_⟩
  intro j
  obtain ⟨e,hp⟩ := hQ j
  let L := Matrix.of fun s t => ((Q s t).val : ℂ)
  have he : (L * F j).submatrix id e = L * (F j).submatrix id e :=
    (Matrix.submatrix_mul_equiv L (F j) id (Equiv.refl _) e).symm
  have hminor : ((L*F j).submatrix id e).det ≠ 0 := he.symm ▸ hp
  exact (fullSelectedRowRank (L * F j) e hminor).trans (Fintype.card_fin _)

end AllPlanes

section Affine

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {E H M N : Type*} {p n a ℓ b : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]

/-- A conull set of the actual real scalar perturbations supplies all
the projected registers on every complex material plane over every
point of this material chart. No moving Grassmann parameters are spent
on rank loss of the registers. -/
theorem ae_affineRegisters_commonProjection
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (basis : Module.Basis (Fin n) ℝ E) (names : Fin b → Fin ℓ ↪ N) (c : M)
    (hℓ : ℓ = (n/20)/5) (hn : 600 ≤ n) (ha : n-2 ≤ a) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x ∈ (extChartAt I c).target,
      ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
      ∃ Q : Matrix (Fin (ℓ/2)) (Fin a) (Fin (b*(ℓ/2)+1)), ∀ j : Fin b,
        let P := Matrix.of (affineIndependentFirstMatrix atlas coords f₀ basis (names j) c (t,x))
        let L := Matrix.of fun u v => ((Q u v).val : ℂ)
        (L * (H₀ * P.map (algebraMap ℝ ℂ))).rank = ℓ/2 := by
  classical
  let W := (extChartAt I c).target
  let P := fun (j : Fin b) (t : Fin p → ℝ) (x : E) =>
    Matrix.of (affineIndependentFirstMatrix atlas coords f₀ basis (names j) c (t,x))
  let bad (j : Fin b) := {t : Fin p → ℝ | ∃ x ∈ W, (P j t x).rank ≤ ℓ-2}
  have hdim : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis basis
  have hfee : Module.finrank ℝ E < (n-(ℓ-2))*(ℓ-(ℓ-2)) := by
    rw [hdim,show ℓ-(ℓ-2) = 2 by omega]
    omega
  have hnull (j : Fin b) : volume (bad j) = 0 :=
    affineIndependentRankProjectionNull atlas coords f₀ hf basis (names j) c hfee
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hnull)] with t ht
  intro x hx H₀ hH
  apply allMaterialPlanes_commonProjection (fun j => P j t x) _ H₀ hH ha (by omega)
  intro j
  have hgood : ¬ (P j t x).rank ≤ ℓ-2 := fun h => ht (mem_iUnion.mpr ⟨j,x,hx,h⟩)
  omega

end Affine

section NumericalRawDirections

variable {O A B U L R J : Type*} [Fintype O] [Fintype A] [Fintype B] [Fintype U]
  [Fintype L] [Fintype R] [Fintype J] {n k : ℕ}

/-- Directions available after freezing the basic firsts: numerical
entries on the unused and two master registers, and the independent
ordinary/scalar material firsts. -/
abbrev ProjectedJointCells (O U A L B R J : Type*) (n : ℕ) :=
  (O × U) ⊕ ((A × L) ⊕ ((B × R) ⊕ (J × Fin n)))

def gridRowRead {V D : Type*} [Fintype V] [Fintype D] (Q : Matrix (Fin k) V ℂ)
    (cell : V → D) : (D → ℂ) →L[ℂ] (Fin k → ℂ) :=
  ContinuousLinearMap.pi fun i => ∑ v, Q i v • ContinuousLinearMap.proj (cell v)

theorem gridRowRead_apply {V D : Type*} [Fintype V] [Fintype D] (Q : Matrix (Fin k) V ℂ)
    (cell : V → D) (w : D → ℂ) : gridRowRead Q cell w = Q.mulVec (fun v => w (cell v)) := by
  funext j
  simp [gridRowRead,Matrix.mulVec,dotProduct,ContinuousLinearMap.sum_apply,smul_eq_mul]

/-- Actual differential on the fixed-basic slice of the joint numerical
and scalar-first parameter space. The same selected projection H acts
on all the basic images and on every independent material first. -/
def projectedJointRegisterRead
    (H : Matrix (Fin k) (Fin n) ℂ) (old : Matrix (Fin n) U ℂ)
    (left : Matrix (Fin n) L ℂ) (right : Matrix (Fin n) R ℂ) :
    (ProjectedJointCells O U A L B R J n → ℂ) →L[ℂ] (RegisteredNames O A B J → Fin k → ℂ) :=
  ContinuousLinearMap.pi (Sum.elim (fun o => gridRowRead (H*old) fun u => .inl (o,u))
    (Sum.elim (fun a => gridRowRead (H*left) fun l => .inr (.inl (a,l)))
      (Sum.elim (fun b => gridRowRead (H*right) fun r => .inr (.inr (.inl (b,r))))
        (fun j => gridRowRead H fun t => .inr (.inr (.inr (j,t)))))))

theorem projectedJointRegisterRead_surjective
    (H : Matrix (Fin k) (Fin n) ℂ) (old : Matrix (Fin n) U ℂ)
    (left : Matrix (Fin n) L ℂ) (right : Matrix (Fin n) R ℂ)
    (ho : (H*old).rank = k) (hl : (H*left).rank = k) (hr : (H*right).rank = k) :
    Function.Surjective (projectedJointRegisterRead (O := O) (A := A) (B := B) (J := J) H old left right) := by
  classical
  have hH : H.rank = k := le_antisymm (by simpa using H.rank_le_card_height)
    (ho.symm.le.trans (Matrix.rank_mul_le_left H old))
  have fill₀ : Function.Surjective (H*old).mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using ho)
  have fill₁ : Function.Surjective (H*left).mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hl)
  have fill₂ : Function.Surjective (H*right).mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr)
  have fillJ : Function.Surjective H.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hH)
  intro Y
  choose x hx using fun o : O => fill₀ (Y (.inl o))
  choose y hy using fun a : A => fill₁ (Y (.inr (.inl a)))
  choose z hz using fun b : B => fill₂ (Y (.inr (.inr (.inl b))))
  choose t ht using fun j : J => fillJ (Y (.inr (.inr (.inr j))))
  let W : ProjectedJointCells O U A L B R J n → ℂ :=
    Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim (fun ij => y ij.1 ij.2)
      (Sum.elim (fun ij => z ij.1 ij.2) (fun ij => t ij.1 ij.2)))
  refine ⟨W,?_⟩
  funext i
  rcases i with i | (i | (i | i))
  · change gridRowRead (H*old) _ W = _
    rw [gridRowRead_apply]
    exact hx i
  · change gridRowRead (H*left) _ W = _
    rw [gridRowRead_apply]
    exact hy i
  · change gridRowRead (H*right) _ W = _
    rw [gridRowRead_apply]
    exact hz i
  · change gridRowRead H _ W = _
    rw [gridRowRead_apply]
    exact ht i

/-- The old line's already-fixed master coefficients contribute their
true affine offsets. Its unused entries vary in the joint election,
while the two master numerical rows and scalar inputs vary on the
other three disjoint types of cells. -/
def projectedJointRegisterValues
    (H : Matrix (Fin k) (Fin n) ℂ) (old : Matrix (Fin n) U ℂ)
    (left : Matrix (Fin n) L ℂ) (right : Matrix (Fin n) R ℂ)
    (oL : Matrix O L ℂ) (oR : Matrix O R ℂ) (w : ProjectedJointCells O U A L B R J n → ℂ) :
    RegisteredNames O A B J → Fin k → ℂ :=
  (Sum.elim (fun o => (H*left).mulVec (oL o) + (H*right).mulVec (oR o)) (fun _ => 0)) +
    projectedJointRegisterRead H old left right w

/-- Projection of each full material reading agrees with the actual
projected register synthesis, simultaneously for every numerical tuple. -/
theorem projectedJointRegisterValues_natural
    (H : Matrix (Fin k) (Fin n) ℂ) (old : Matrix (Fin n) U ℂ)
    (left : Matrix (Fin n) L ℂ) (right : Matrix (Fin n) R ℂ)
    (oL : Matrix O L ℂ) (oR : Matrix O R ℂ) (w : ProjectedJointCells O U A L B R J n → ℂ)
    (j : RegisteredNames O A B J) :
    projectedJointRegisterValues H old left right oL oR w j =
      H.mulVec (projectedJointRegisterValues 1 old left right oL oR w j) := by
  let Iₙ : Matrix (Fin n) (Fin n) ℂ := 1
  have unit {S : Type*} (F : Matrix (Fin n) S ℂ) : Iₙ * F=F := Matrix.one_mul F
  rcases j with o | (a | (b | j))
  · let cell (u : U) : ProjectedJointCells O U A L B R J n := .inl (o,u)
    change (H*left).mulVec (oL o) + (H*right).mulVec (oR o) + gridRowRead (H*old) cell w =
      H.mulVec ((Iₙ*left).mulVec (oL o) + (Iₙ*right).mulVec (oR o) + gridRowRead (Iₙ*old) cell w)
    simp only [unit,gridRowRead_apply,Matrix.mulVec_add,Matrix.mulVec_mulVec]
  · let cell (l : L) : ProjectedJointCells O U A L B R J n := .inr (.inl (a,l))
    change 0 + gridRowRead (H*left) cell w = H.mulVec (0 + gridRowRead (Iₙ*left) cell w)
    simp only [unit,zero_add,gridRowRead_apply,Matrix.mulVec_mulVec]
  · let cell (r : R) : ProjectedJointCells O U A L B R J n := .inr (.inr (.inl (b,r)))
    change 0 + gridRowRead (H*right) cell w = H.mulVec (0 + gridRowRead (Iₙ*right) cell w)
    simp only [unit,zero_add,gridRowRead_apply,Matrix.mulVec_mulVec]
  · let cell (t : Fin n) : ProjectedJointCells O U A L B R J n := .inr (.inr (.inr (j,t)))
    change 0 + gridRowRead H cell w = H.mulVec (0 + gridRowRead Iₙ cell w)
    simp only [Iₙ,zero_add,gridRowRead_apply,Matrix.one_mulVec]

theorem projectedJointRegisterValues_submersive
    (H : Matrix (Fin k) (Fin n) ℂ) (old : Matrix (Fin n) U ℂ)
    (left : Matrix (Fin n) L ℂ) (right : Matrix (Fin n) R ℂ)
    (oL : Matrix O L ℂ) (oR : Matrix O R ℂ) (w : ProjectedJointCells O U A L B R J n → ℂ)
    (ho : (H*old).rank = k) (hl : (H*left).rank = k) (hr : (H*right).rank = k) :
    Function.Surjective (fderiv ℂ (projectedJointRegisterValues H old left right oL oR) w) := by
  let G := projectedJointRegisterRead (O := O) (A := A) (B := B) (J := J) H old left right
  let c : RegisteredNames O A B J → Fin k → ℂ :=
    Sum.elim (fun o => (H*left).mulVec (oL o) + (H*right).mulVec (oR o)) (fun _ => 0)
  have h : HasFDerivAt (fun x => c + G x) G w := by
    simpa only using! G.hasFDerivAt.const_add c
  rw [show fderiv ℂ (projectedJointRegisterValues H old left right oL oR) w = G from h.fderiv]
  exact projectedJointRegisterRead_surjective H old left right ho hl hr

/-- Retaining the full width cannot decrease the rank attained on a named
minor. The unused column type is independent for each register. -/
private theorem promoteRegisterRank {S : Type*} [Fintype S] {a t ℓ : ℕ}
    (G : Matrix (Fin t) (Fin a) ℂ) (H : Matrix (Fin a) (Fin n) ℂ)
    (F : Matrix (Fin n) S ℝ) (e : Fin ℓ ↪ S)
    (h : (G*(H*(F.submatrix id e).map (algebraMap ℝ ℂ))).rank=t) :
    ((G*H)*F.map (algebraMap ℝ ℂ)).rank=t := by
  let φ := algebraMap ℝ ℂ
  let P := (G*H)*F.map φ
  have hs : P.submatrix id e=G*(H*(F.submatrix id e).map φ) := by
    calc
      _ = (G*H)*(F.map φ).submatrix id e :=
        (Matrix.submatrix_mul_equiv (G*H) (F.map φ) id (Equiv.refl _) e).symm
      _ = _ := Matrix.mul_assoc G H ((F.submatrix id e).map φ)
  have atMinor : (P.submatrix id e).rank=t := (congrArg Matrix.rank hs).trans h
  exact le_antisymm (by simpa only [Fintype.card_fin] using P.rank_le_card_height)
    (atMinor.symm.le.trans (P.rank_submatrix_le id e))

/-- Combining the common finite grid with the genuine joint directions:
the three basic registers may have different full widths, and each
nominates ell of its original axes. One integer projection on the moving
complex material plane works for every original line, both master
families, and every independent scalar simultaneously. -/
theorem threeRegisters_projectedRanks {a ℓ : ℕ}
    (old : Matrix (Fin n) U ℝ) (left : Matrix (Fin n) L ℝ) (right : Matrix (Fin n) R ℝ)
    (oldAxis : Fin ℓ ↪ U) (leftAxis : Fin ℓ ↪ L) (rightAxis : Fin ℓ ↪ R)
    (ho : ℓ-1 ≤ (old.submatrix id oldAxis).rank) (hl : ℓ-1 ≤ (left.submatrix id leftAxis).rank)
    (hr : ℓ-1 ≤ (right.submatrix id rightAxis).rank)
    (H : Matrix (Fin a) (Fin n) ℂ) (hH : H.rank = a) (ha : n-2 ≤ a) (hℓ : 6 ≤ ℓ) :
    ∃ Q : Matrix (Fin (ℓ/2)) (Fin a) (Fin (3*(ℓ/2)+1)),
      let T := (Matrix.of fun i j => ((Q i j).val : ℂ)) * H
      let φ := algebraMap ℝ ℂ
      (T*old.map φ).rank = ℓ/2 ∧ (T*left.map φ).rank = ℓ/2 ∧ (T*right.map φ).rank = ℓ/2 := by
  classical
  let V (j : Fin 3) : Matrix (Fin n) (Fin ℓ) ℝ :=
    if j = 0 then old.submatrix id oldAxis else
      if j = 1 then left.submatrix id leftAxis else right.submatrix id rightAxis
  have hV (j : Fin 3) : ℓ-1 ≤ (V j).rank := by
    by_cases h₀ : j = 0
    · simpa [V,h₀] using ho
    · by_cases h₁ : j=1
      · simpa [V,h₀,h₁] using hl
      · simpa [V,h₀,h₁] using hr
  obtain ⟨Q,hQ⟩ := allMaterialPlanes_commonProjection V hV H hH ha hℓ
  let G := Matrix.of fun i j => ((Q i j).val : ℂ)
  let φ := algebraMap ℝ ℂ
  have selected (j : Fin 3) : (G*(H*(V j).map φ)).rank=ℓ/2 := hQ j
  have e₀ : V 0=old.submatrix id oldAxis := if_pos rfl
  have e₁ : V 1=left.submatrix id leftAxis := by simp only [V,show (1:Fin 3)≠0 by decide,if_false,if_true]
  have e₂ : V 2=right.submatrix id rightAxis := by simp only [V,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false]
  have p₀ := selected 0
  have p₁ := selected 1
  have p₂ := selected 2
  rw [e₀] at p₀
  rw [e₁] at p₁
  rw [e₂] at p₂
  exact ⟨Q,promoteRegisterRank G H old oldAxis p₀,promoteRegisterRank G H left leftAxis p₁,
    promoteRegisterRank G H right rightAxis p₂⟩

/-- The same grid and three certified register ranks give an actual
submersion on the shared joint numerical and raw coordinates. -/
theorem threeRegisters_projectedJointSubmersion {a ℓ : ℕ}
    (old : Matrix (Fin n) U ℝ) (left : Matrix (Fin n) L ℝ) (right : Matrix (Fin n) R ℝ)
    (oldAxis : Fin ℓ ↪ U) (leftAxis : Fin ℓ ↪ L) (rightAxis : Fin ℓ ↪ R)
    (ho : ℓ-1 ≤ (old.submatrix id oldAxis).rank) (hl : ℓ-1 ≤ (left.submatrix id leftAxis).rank)
    (hr : ℓ-1 ≤ (right.submatrix id rightAxis).rank)
    (H : Matrix (Fin a) (Fin n) ℂ) (hH : H.rank = a) (ha : n-2 ≤ a) (hℓ : 6 ≤ ℓ) :
    ∃ Q : Matrix (Fin (ℓ/2)) (Fin a) (Fin (3*(ℓ/2)+1)),
      let T := (Matrix.of fun i j => ((Q i j).val : ℂ)) * H
      let φ := algebraMap ℝ ℂ
      ∀ (oL : Matrix O L ℂ) (oR : Matrix O R ℂ) (w : ProjectedJointCells O U A L B R J n → ℂ),
        Function.Surjective (fderiv ℂ (projectedJointRegisterValues T (old.map φ) (left.map φ)
          (right.map φ) oL oR) w) := by
  obtain ⟨Q,h₀,h₁,h₂⟩ := threeRegisters_projectedRanks old left right oldAxis leftAxis rightAxis
    ho hl hr H hH ha hℓ
  let T := (Matrix.of fun i j => ((Q i j).val : ℂ)) * H
  let φ := algebraMap ℝ ℂ
  exact ⟨Q,fun oL oR w => projectedJointRegisterValues_submersive T (old.map φ) (left.map φ)
    (right.map φ) oL oR w h₀ h₁ h₂⟩

end NumericalRawDirections

end CriticalEmbedding.Coefficients
