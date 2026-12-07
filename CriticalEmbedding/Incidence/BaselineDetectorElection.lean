import CriticalEmbedding.Incidence.FundedRegisterRows
import CriticalEmbedding.Incidence.SiteCutoffs
import CriticalEmbedding.Coefficients.Continuation.DetectorHostCover
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# One detector for the physical baseline and the full pulse interval

A single extra scalar row probing a named coefficient makes the baseline
Gram matrix nonsingular at a corank-one point where that coefficient is
nonzero. One adjugate column gives a polynomial representative of the line
there. It extends to the entire host without an eigenvector orientation or
a denominator involving any eigenvalue separation.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.DetectorElection

open scoped BigOperators Classical ContDiff
open Matrix Set Metric Manifold MeasureTheory
open CriticalEmbedding.Coefficients.Continuation

variable {n q m : ℕ}

/-- The matrix of the named linear combination, enlarged by the single
coordinate reading `t ↦ t p`. -/
def probeMatrix (rows : Fin q → Matrix (Fin n) (Fin n) ℝ) (p : Fin q) :
    Matrix ((Fin n × Fin n) ⊕ Unit) (Fin q) ℝ := fun s i =>
  match s with
  | .inl (a,b) => rows i a b
  | .inr _ => if i = p then 1 else 0

def probeGram (rows : Fin q → Matrix (Fin n) (Fin n) ℝ) (p : Fin q) : Matrix (Fin q) (Fin q) ℝ :=
  (probeMatrix rows p).transpose * probeMatrix rows p

/-- Polynomial coefficients of a representative determined by the physical
row `p`; meaningful even at points where its Gram determinant vanishes. -/
def probeRepresentative (rows : Fin q → Matrix (Fin n) (Fin n) ℝ) (p : Fin q) : Fin q → ℝ :=
  (probeGram rows p).adjugate.col p

private theorem probe_on_material (rows : Fin q → Matrix (Fin n) (Fin n) ℝ) (p : Fin q)
    (t : Fin q → ℝ) (a b : Fin n) :
    (probeMatrix rows p).mulVec t (.inl (a,b)) = combination rows t a b := by
  simp [probeMatrix,Matrix.mulVec,dotProduct,combination,Matrix.sum_apply,Matrix.smul_apply,mul_comm]

private theorem probe_on_coordinate (rows : Fin q → Matrix (Fin n) (Fin n) ℝ) (p : Fin q) (t : Fin q → ℝ) :
    (probeMatrix rows p).mulVec t (.inr ()) = t p := by
  simp [probeMatrix,Matrix.mulVec,dotProduct,ite_mul]

private theorem proportional_to_baseline {rows : Fin q → Matrix (Fin n) (Fin n) ℝ}
    (hr : BaselineCorankAtMostOne rows) {w : Fin q → ℝ} (hw : w ≠ 0) (hker : combination rows w = 0)
    (v : Fin q → ℝ) (hv : combination rows v = 0) : ∃ c : ℝ, c • w = v := by
  let K := LinearMap.ker (combinationLinearMap rows)
  let W : K := ⟨w,hker⟩
  let V : K := ⟨v,hv⟩
  have hn : W ≠ 0 := fun h => hw (congrArg Subtype.val h)
  letI : Nontrivial K := ⟨⟨W,0,hn⟩⟩
  have hdim : Module.finrank ℝ K = 1 := Nat.le_antisymm hr (Module.finrank_pos (R := ℝ) (M := K))
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hn V
  exact ⟨c,congrArg Subtype.val hc⟩

private theorem gram_zero_iff {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix I J ℝ) (v : J → ℝ) : (P.transpose * P).mulVec v = 0 ↔ P.mulVec v = 0 := by
  rw [← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have hs := Matrix.dotProduct_transpose_mulVec P v (P.mulVec v)
    rw [h, dotProduct_zero] at hs
    have hsum : (∑ i, P.mulVec v i * P.mulVec v i) = 0 := hs.symm
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (P.mulVec v j))).mp hsum i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi).elim id id
  · intro h
    rw [h,Matrix.mulVec_zero]

/-- A nonzero baseline relation with a nonzero `p` coordinate makes the
one-probe Gram nonsingular. The input corank bound applies to the physical
row-combination map itself. -/
theorem probeGram_det_ne_zero {rows : Fin q → Matrix (Fin n) (Fin n) ℝ} (hr : BaselineCorankAtMostOne rows)
    (p : Fin q) (w : Fin q → ℝ) (hp : w p ≠ 0) (hw : combination rows w = 0) :
    (probeGram rows p).det ≠ 0 := by
  intro hdet
  obtain ⟨v,hv,hgram⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hz := (gram_zero_iff (probeMatrix rows p) v).mp hgram
  have hmat : combination rows v = 0 := by
    ext a b
    exact (probe_on_material rows p v a b).symm.trans (congrFun hz (.inl (a,b)))
  have hvp : v p = 0 := (probe_on_coordinate rows p v).symm.trans (congrFun hz (.inr ()))
  have hwn : w ≠ 0 := fun h => hp (congrFun h p)
  obtain ⟨c,hc⟩ := proportional_to_baseline hr hwn hw v hmat
  have cp : c * w p = 0 := (congrFun hc p).trans hvp
  have hcz := (mul_eq_zero.mp cp).resolve_right hp
  exact hv (by rw [← hc,hcz,zero_smul])

/-- The exact algebraic identity relating the chosen adjugate column to
the original row relation, with no pointwise choice of a sign. -/
theorem probeRepresentative_identity {rows : Fin q → Matrix (Fin n) (Fin n) ℝ}
    (p : Fin q) (w : Fin q → ℝ) (hw : combination rows w = 0) :
    w p • probeRepresentative rows p = (probeGram rows p).det • w := by
  let B := probeMatrix rows p
  let H := probeGram rows p
  have hBw (j) : B.mulVec w j = Sum.elim (fun _ => 0) (fun _ => w p) j := by
    rcases j with ⟨a,b⟩ | ⟨⟩
    · exact (probe_on_material rows p w a b).trans (congrFun (congrFun hw a) b)
    · exact probe_on_coordinate rows p w
  have hHw : H.mulVec w = w p • Pi.single p (1 : ℝ) := by
    change (B.transpose * B).mulVec w = _
    rw [← Matrix.mulVec_mulVec]
    funext i
    change (∑ j, B j i * B.mulVec w j) = w p * (Pi.single p (1 : ℝ) : Fin q → ℝ) i
    simp only [Fintype.sum_sum_type, hBw, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
      Fintype.sum_unique,zero_add]
    by_cases hi : i = p <;> simp [B,probeMatrix,Pi.single_apply,hi,eq_comm]
  have h := congrArg H.adjugate.mulVec hHw
  simpa only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_smul,Matrix.mulVec_single_one,H,probeRepresentative] using h.symm

/-- On the nonzero-pivot part of the true loss set the polynomial reading
represents the full actual relation with a nonzero normalization. -/
theorem exists_nonzero_probe_scale {rows : Fin q → Matrix (Fin n) (Fin n) ℝ} (hr : BaselineCorankAtMostOne rows)
    (p : Fin q) (w : Fin q → ℝ) (hp : w p ≠ 0) (hw : combination rows w = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ probeRepresentative rows p = c • w := by
  have hd := probeGram_det_ne_zero hr p w hp hw
  refine ⟨(w p)⁻¹ * (probeGram rows p).det, mul_ne_zero (inv_ne_zero hp) hd, ?_⟩
  have he := congrArg (fun z : Fin q → ℝ => (w p)⁻¹ • z) (probeRepresentative_identity p w hw)
  simpa [smul_smul,hp] using he

section Smooth

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [ChartedSpace E Y]

private theorem smooth_product {J : Type*} (f : J → Y → ℝ) (hf : ∀ j, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f j))
    (s : Finset J) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => ∏ j ∈ s, f j y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiff_const : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun _ : Y => (1 : ℝ)))
  | insert j s hj ih => simpa only [Finset.prod_insert hj,Pi.mul_def] using (hf j).mul ih

private theorem smooth_determinant {I : Type*} [Fintype I] [DecidableEq I] (A : Y → Matrix I I ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => A y i j)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => (A y).det) := by
  simp_rw [Matrix.det_apply']
  apply ContMDiff.sum
  intro σ _
  exact contMDiff_const.mul (smooth_product (fun i y => A y (σ i) i) (fun i => hA (σ i) i) Finset.univ)

/-- Every adjugate reading is a single smooth scalar function on the
whole host, even where the selected material row loses its pivot property. -/
theorem smooth_probeRepresentative (rows : Y → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hrows : ∀ i a b, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => rows y i a b)) (p i : Fin q) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => probeRepresentative (rows y) p i) := by
  have smoothB (k : (Fin n × Fin n) ⊕ Unit) (j : Fin q) :
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => probeMatrix (rows y) p k j) := by
    rcases k with ⟨a,b⟩ | ⟨⟩
    · exact hrows j a b
    · exact contMDiff_const
  have smoothH (j k : Fin q) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => probeGram (rows y) p j k) := by
    change ContMDiff _ _ _ (fun y => ∑ s, probeMatrix (rows y) p s j * probeMatrix (rows y) p s k)
    exact ContMDiff.sum fun s _ => (smoothB s j).mul (smoothB s k)
  change ContMDiff _ _ _ (fun y => (probeGram (rows y) p).adjugate i p)
  simp_rw [Matrix.adjugate_apply]
  apply smooth_determinant
  intro a b
  by_cases hp : a = p
  · subst a
    simp only [Matrix.updateRow_self]
    exact contMDiff_const
  · simpa only [Matrix.updateRow_ne hp] using smoothH a b

end Smooth

/-- Decode one common parameter array into one real code vector per actual
measured name. -/
def rowCode (p : Fin (q*m) → ℝ) (i : Fin q) (k : Fin m) : ℝ := p (finProdFinEquiv (i,k))

private theorem hostEquation_eq_aggregate {Y : Type*} (receiver : Fin q → Fin 2) (D z w : Y → Fin q → ℝ)
    (a : Fin 2) (p : Fin (q*m) → ℝ) (y : Y) :
    detectorCodeEquation (fun i y => if receiver i = a then w y i * (z y i / D y i) else 0) (p,y) =
      aggregate receiver (D y) (z y) (rowCode p) (w y) a := by
  classical
  funext k
  simp only [detectorCodeEquation,aggregate,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : receiver i = a
  · simp [hi,rowCode,div_eq_mul_inv,mul_assoc]
  · simp [hi]

private theorem aggregate_scale (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (p : Fin q → Fin m → ℝ)
    (w : Fin q → ℝ) (c : ℝ) (a : Fin 2) : aggregate receiver D z p (c • w) a = c • aggregate receiver D z p w a := by
  classical
  unfold aggregate
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : receiver i = a
  · simp [hi,smul_smul,div_eq_mul_inv,mul_assoc]
  · simp [hi]

/-- The actual full defect set of a finite material table in coordinates. -/
def defect {X : Type*} (rows : X → Fin q → Matrix (Fin n) (Fin n) ℝ) : Set X :=
  {x | ∃ w, w ≠ 0 ∧ combination (rows x) w = 0}

/-- A countable collection of finite-dimensional hosts contains the defect
set. Each chart carries only the baseline entries and the actual gains
`z_i / D_i` as smooth functions. One common constant array detects all
actual relations, including all marks representing a pulse value. It lies
in any prescribed region of positive parameter measure. -/
theorem exists_detecting_code_on_hosts {X J : Type*} [Countable J]
    (E Y : J → Type*) [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)] [∀ j, TopologicalSpace (Y j)] [∀ j, ChartedSpace (E j) (Y j)]
    [∀ j, IsManifold 𝓘(ℝ,E j) ∞ (Y j)] [∀ j, SecondCountableTopology (Y j)]
    (rows : X → Fin q → Matrix (Fin n) (Fin n) ℝ) (receiver : Fin q → Fin 2) (D z : X → Fin q → ℝ)
    (hpos : ∀ x i, 0 < D x i) (hcorank : ∀ x, BaselineCorankAtMostOne (rows x))
    (domain : ∀ j, Set (Y j)) (mark : ∀ j, Y j → X)
    (hcover : ∀ x ∈ defect rows, ∃ j y, y ∈ domain j ∧ mark j y = x)
    (hrows : ∀ j i a b, ContMDiff 𝓘(ℝ,E j) 𝓘(ℝ,ℝ) ∞ (fun y => rows (mark j y) i a b))
    (hgains : ∀ j i, ContMDiff 𝓘(ℝ,E j) 𝓘(ℝ,ℝ) ∞ (fun y => z (mark j y) i / D (mark j y) i))
    (hactive : ∀ x w, w ≠ 0 → combination (rows x) w = 0 → ∃ i, w i * z x i ≠ 0)
    (hdim : ∀ j, Module.finrank ℝ (E j) < m) (U : Set (Fin (q*m) → ℝ)) (hU : 0 < volume U) :
    ∃ p ∈ U, ∀ x, DetectsRelations (rows x) receiver (D x) (z x) (rowCode p) := by
  classical
  let rep (k : J × Fin q) (y : Y k.1) := probeRepresentative (rows (mark k.1 y)) k.2
  let weight (a : Fin 2) (k : J × Fin q) (i : Fin q) (y : Y k.1) :=
    if receiver i = a then rep k y i * (z (mark k.1 y) i / D (mark k.1 y) i) else 0
  let Z (k : J × Fin q) : Set (Y k.1) := {y | y ∈ domain k.1 ∧ ∃ w,
    w k.2 * z (mark k.1 y) k.2 ≠ 0 ∧ combination (rows (mark k.1 y)) w = 0}
  have hsm (a : Fin 2) (k : J × Fin q) (i : Fin q) : ContMDiff 𝓘(ℝ,E k.1) 𝓘(ℝ,ℝ) ∞ (weight a k i) := by
    by_cases h : receiver i = a
    · simpa only [weight,rep,if_pos h,Pi.mul_def] using
        (smooth_probeRepresentative (fun y => rows (mark k.1 y)) (hrows k.1) k.2 i).mul (hgains k.1 i)
    · simpa [weight,h] using (contMDiff_const : ContMDiff 𝓘(ℝ,E k.1) 𝓘(ℝ,ℝ) ∞ (fun _ : Y k.1 => (0 : ℝ)))
  have live (k : J × Fin q) (y : Y k.1) (hy : y ∈ Z k) :
      (∃ i, weight 0 k i y ≠ 0) ∨ ∃ i, weight 1 k i y ≠ 0 := by
    obtain ⟨_, w, hprod, hw⟩ := hy
    let x := mark k.1 y
    have hp : w k.2 ≠ 0 := left_ne_zero_of_mul hprod
    have hz : z x k.2 ≠ 0 := right_ne_zero_of_mul hprod
    obtain ⟨c,hc,hrep⟩ := exists_nonzero_probe_scale (hcorank x) k.2 w hp hw
    have hval : rep k y k.2 ≠ 0 := by
      change probeRepresentative (rows x) k.2 k.2 ≠ 0
      rw [hrep,Pi.smul_apply]
      exact mul_ne_zero hc hp
    have hread : weight (receiver k.2) k k.2 y ≠ 0 := by
      simp only [weight,if_pos rfl]
      exact mul_ne_zero hval (div_ne_zero hz (hpos x k.2).ne')
    have htype (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases htype (receiver k.2) with h | h
    · exact Or.inl ⟨k.2,h ▸ hread⟩
    · exact Or.inr ⟨k.2,h ▸ hread⟩
  obtain ⟨p,hp,hcode⟩ := (commonCodeOnCountablyManyDetectorHosts
    (fun k : J × Fin q => E k.1) (fun k => Y k.1) (weight 0) (weight 1) (hsm 0) (hsm 1)
    Z live (fun k => hdim k.1)).2 U hU
  refine ⟨p,hp,?_⟩
  intro x
  refine ⟨hpos x,?_⟩
  intro w hw hrel
  obtain ⟨index,hactive⟩ := hactive x w hw hrel
  obtain ⟨j,y,hy,hxy⟩ := hcover x ⟨w,hw,hrel⟩
  subst x
  let k : J × Fin q := (j,index)
  have hyZ : y ∈ Z k := ⟨hy,w,hactive,hrel⟩
  obtain ⟨c,_,hc⟩ := exists_nonzero_probe_scale (hcorank (mark j y)) index w (left_ne_zero_of_mul hactive) hrel
  by_contra! hzero
  apply hcode k y hyZ
  have hz (a : Fin 2) : detectorCodeEquation (weight a k) (p,y) = 0 := by
    change detectorCodeEquation
      (fun i (y : Y j) => if receiver i = a then probeRepresentative (rows (mark j y)) index i *
        (z (mark j y) i / D (mark j y) i) else 0) (p,y) = 0
    rw [hostEquation_eq_aggregate receiver (fun y => D (mark j y)) (fun y => z (mark j y))
      (fun y => probeRepresentative (rows (mark j y)) index) a p y, hc, aggregate_scale, hzero a, smul_zero]
  exact ⟨hz 0,hz 1⟩

/-- The measured amplitude, grouped by actual target, supplies the active
pivot whenever one eligible core contains the marked point. Positivity of
one site's bump survives all other sites of that name. -/
theorem active_pivot_of_sites {X S : Type*} [Fintype S]
    (rows : X → Fin q → Matrix (Fin n) (Fin n) ℝ) (K : S → Set X) (target : S → Fin q)
    (χ : S → X → ℝ) (hcover : defect rows ⊆ ⋃ s, K s) (hpos : ∀ s x, 0 ≤ χ s x)
    (hone : ∀ s x, x ∈ K s → χ s x = 1)
    (helig : ∀ s x, x ∈ K s → ∀ w, w ≠ 0 → combination (rows x) w = 0 → w (target s) ≠ 0) :
    ∀ x w, w ≠ 0 → combination (rows x) w = 0 → ∃ i, w i * siteAmplitude target χ i x ≠ 0 := by
  intro x w hw hrel
  obtain ⟨s,hs⟩ := mem_iUnion.mp (hcover (show x ∈ defect rows from ⟨w,hw,hrel⟩))
  refine ⟨target s,mul_ne_zero (helig s x hs w hw hrel) ?_⟩
  have hle := site_le_siteAmplitude target χ hpos s x
  rw [hone s x hs] at hle
  exact (lt_of_lt_of_le zero_lt_one hle).ne'

/-- Flatten the actual material array to its finite list of entries. -/
def materialCoordinates (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n × Fin n) → ℝ) where
  toFun D ij := D ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise independence gives one positive separation in the coordinate
sup norm for all unit coefficient vectors and all compact marks. This also
covers a zero-dimensional coefficient space or an empty parameter space. -/
theorem compact_row_lower_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (rows : X → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hrows : ∀ i a b, Continuous (fun x => rows x i a b)) (hinj : AllRowsIndependent rows) :
    ∃ c : ℝ, 0 < c ∧ ∀ x t, c * ‖t‖ ≤ ‖materialCoordinates n (combination (rows x) t)‖ := by
  let L := fun x => (materialCoordinates n).comp (combinationLinearMap (rows x))
  let eval : X × (Fin q → ℝ) → ((Fin n × Fin n) → ℝ) := fun s => L s.1 s.2
  have hcont : Continuous eval := by
    apply continuous_pi
    intro ij
    change Continuous (fun s : X × (Fin q → ℝ) => combination (rows s.1) s.2 ij.1 ij.2)
    simp only [combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul
      ((hrows i ij.1 ij.2).comp continuous_fst)
  let B := Set.univ (α := X) ×ˢ sphere (0 : Fin q → ℝ) 1
  have hK : IsCompact B := isCompact_univ.prod (isCompact_sphere _ _)
  have hpos (s : X × (Fin q → ℝ)) (hs : s ∈ B) : 0 < ‖eval s‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hmat : combination (rows s.1) s.2 = 0 := by ext a b; exact congrFun hz (a,b)
    have ht : s.2 = 0 := hinj s.1 (hmat.trans (map_zero (combinationLinearMap (rows s.1))).symm)
    have hu := mem_sphere_zero_iff_norm.mp hs.2
    simp [ht] at hu
  obtain ⟨c,hc,hfloor⟩ := hK.exists_forall_le' hcont.norm.continuousOn hpos
  refine ⟨c,hc,?_⟩
  intro x t
  change c * ‖t‖ ≤ ‖L x t‖
  by_cases ht : t = 0
  · simp [ht]
  · let v := ‖t‖⁻¹ • t
    have hn := norm_ne_zero_iff.mpr ht
    have hunit : ‖v‖ = 1 := by
      simp [v,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg t)),hn]
    have hb : (x,v) ∈ B := ⟨mem_univ _,mem_sphere_zero_iff_norm.mpr hunit⟩
    have hh := mul_le_mul_of_nonneg_right (hfloor (x,v) hb) (norm_nonneg t)
    have hrec : ‖t‖ • v = t := by simp [v,smul_smul,hn]
    have hval : ‖L x t‖ = ‖eval (x,v)‖ * ‖t‖ := by
      calc
        ‖L x t‖ = ‖L x (‖t‖ • v)‖ := by rw [hrec]
        _ = _ := by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg t),mul_comm]
    exact hh.trans_eq hval.symm

/-- Choose the single code used at every angle and pulse, and assemble the
rank-two exclusion for the actual M1 table. A host parameterizes the
baseline mark `x` only: the angular variables never multiply the dimension
in the detector-code election. -/
theorem exists_common_full_rank_table {X Θ J N O Q T S : Type*} [Countable J]
    [Fintype N] [Fintype O] [Fintype Q] [Fintype T] [Fintype S]
    (E Y : J → Type*) [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)] [∀ j, TopologicalSpace (Y j)] [∀ j, ChartedSpace (E j) (Y j)]
    [∀ j, IsManifold 𝓘(ℝ,E j) ∞ (Y j)] [∀ j, SecondCountableTopology (Y j)]
    (layout : Fin 2 → MasterGroup.Layout (Fin (m+12)) Q T) (enabled : X → Fin 2 → Prop)
    (old : X → N → O → ℝ) (fallback : X → Fin 2 → MasterGroup.PaidName Q T → O → ℝ)
    (name : Fin q ≃ MasterGroup.FullName N Q T) (receiver : Fin q → Fin 2) (D : X → Fin q → ℝ)
    (δ : ℝ) (hδ : δ ≠ 0) (angles₁ angles₂ : X → Θ → Fin 2 → Fin (m+12) → ℝ)
    (P : X → Matrix (Fin n) (MasterGroup.FullVertex O (Fin (m+12)) Q T) ℝ)
    (domain : ∀ j, Set (Y j)) (mark : ∀ j, Y j → X) (hdim : ∀ j, Module.finrank ℝ (E j) < m)
    (target : S → Fin q) (χ : S → X → ℝ) (K : S → Set X)
    (hχ : ∀ s x, 0 ≤ χ s x) (hone : ∀ s x, x ∈ K s → χ s x = 1)
    (U : Set (Fin (q*m) → ℝ)) (hU : 0 < volume U) :
    let B := fun x i => Funded.covectorSquare (MasterGroup.tableFirst layout (enabled x) (old x) (fallback x) (name i))
    let rows := fun x => actualRows (P x) (B x)
    let z := fun x i => siteAmplitude target χ i x
    let H := fun x θ => MasterGroup.tableHessian (Q := Q) (T := T) (O := O) (angles₁ x θ) (angles₂ x θ)
    let table := fun (C : Matrix (Fin (m+12)) (Fin m) ℝ) (p : Fin (q*m) → ℝ) x θ => coordinateMasterRows (P x) (B x) receiver (D x) (z x) δ C (rowCode p) (H x θ)
    (∀ x i, 0 < D x i) → (∀ x, BaselineCorankAtMostOne (rows x)) →
    (∀ x ∈ defect rows, ∃ j y, y ∈ domain j ∧ mark j y = x) →
    (∀ j i a b, ContMDiff 𝓘(ℝ,E j) 𝓘(ℝ,ℝ) ∞ (fun y => rows (mark j y) i a b)) →
    (∀ j i, ContMDiff 𝓘(ℝ,E j) 𝓘(ℝ,ℝ) ∞ (fun y => z (mark j y) i / D (mark j y) i)) →
    defect rows ⊆ ⋃ s, K s →
    (∀ s x, x ∈ K s → ∀ w, w ≠ 0 → combination (rows x) w = 0 → w (target s) ≠ 0) →
    (∀ x a, ¬ enabled x a → ∀ i, receiver i = a → z x i = 0) →
    ∃ (C : Matrix (Fin (m+12)) (Fin m) ℝ) (p : Fin (q*m) → ℝ), p ∈ U ∧ CodeMinorsNonzero C ∧
      (∀ x, DetectsRelations (rows x) receiver (D x) (z x) (rowCode p)) ∧
      ∀ x θ,
        let F := MasterGroup.tableFormal layout (enabled x) (old x) (fallback x) name receiver
          (D x) (z x) δ C (rowCode p) (angles₁ x θ) (angles₂ x θ)
        (∀ t, evaluate (P x) (F t) = 0 → (F t).rank ≤ 2) → Function.Injective (combinationLinearMap (table C p x θ)) := by
  intro B rows z H table hpos hcorank hcover hrows hgain hcores helig hoff
  obtain ⟨C,hminor,hdist⟩ := exists_constant_distance_code (k := m+12) (m := m) (by omega)
  have hactive := active_pivot_of_sites rows K target χ hcores hχ hone helig
  obtain ⟨p,hp,hdetect⟩ := exists_detecting_code_on_hosts E Y rows receiver D z hpos hcorank domain mark hcover
    hrows hgain hactive hdim U hU
  refine ⟨C,p,hp,hminor,hdetect,?_⟩
  intro x θ F hrank
  exact MasterGroup.actual_table_independent layout (enabled x) (old x) (fallback x) name receiver (D x) (z x)
    δ hδ C (rowCode p) (angles₁ x θ) (angles₂ x θ) (P x) hdist (hdetect x) (hoff x) hrank

end CriticalEmbedding.Incidence.DetectorElection
