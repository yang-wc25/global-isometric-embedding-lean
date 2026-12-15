import CriticalEmbedding.Endpoint.AngularTaylorCubature

/-!
A signed stencil for freezing the centre, not a replacement of the positive
angular rule. It reproduces TOTAL degree P, including constant terms. Every
jet remainder therefore uses only one derivative of order P+1.
-/
noncomputable section
open Set Metric GlobalEmbedding.Offline
open scoped BigOperators Topology ContDiff Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint
set_option maxHeartbeats 850000

private theorem fresh_stencil_image {I V : Type} [Fintype I] (v : V → I → ℝ) :
    ∃ (S : Finset V) (a : V → I → ℝ), ∀ y,
    v y = ∑ u ∈ S, (∑ i, v y i * a u i) • v u := by
  classical
  let L := Finsupp.linearCombination ℝ v
  let b := Module.Free.chooseBasis ℝ (LinearMap.range L)
  have repr (i : Module.Free.ChooseBasisIndex ℝ (LinearMap.range L)) :
      ∃ f, L f = (b i).val := (b i).property
  choose row hit using repr
  let F := b.constr ℝ row
  have right : L.comp F = (LinearMap.range L).subtype := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply]
    change L ((b.constr ℝ row) (b i)) = (b i).val
    rw [Module.Basis.constr_basis]
    exact hit i
  obtain ⟨G,extG⟩ := LinearMap.exists_extend F
  have idG (y : V) : L (G (v y)) = v y := by
    have inL : v y ∈ LinearMap.range L :=
      ⟨Finsupp.single y 1,by simp [L]⟩
    let z : LinearMap.range L := ⟨v y,inL⟩
    change L ((G.comp (LinearMap.range L).subtype) z) = z.val
    rw [extG,←LinearMap.comp_apply,right]
    rfl
  let entry (i : I) := G (Pi.single i 1)
  let S := Finset.univ.biUnion fun i => (entry i).support
  refine ⟨S,fun u i => entry i u,?_⟩
  intro y
  have basis : v y = ∑ i, v y i • (Pi.single i 1 : I → ℝ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have linear (i : I) : L (entry i) = ∑ u ∈ S, entry i u • v u := by
    apply Finsupp.linearCombination_apply_of_mem_supported
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩
  calc
    v y = L (G (v y)) := (idG y).symm
    _ = L (G (∑ i, v y i • (Pi.single i 1 : I → ℝ))) :=
      congrArg (fun z => L (G z)) basis
    _ = ∑ i, v y i • L (entry i) := by
      simp only [map_sum,map_smul,entry]
    _ = _ := by
      simp only [linear,Finset.smul_sum,Finset.sum_smul,smul_smul]
      rw [Finset.sum_comm]

variable {n P : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

abbrev FreshStencilWord (n P : ℕ) := Σ k : Fin (P+1), Fin k.val → Fin n

def freshStencilValue (x : X) (i : FreshStencilWord n P) : ℝ :=
  ∏ l, x (i.2 l)

def freshStencilPoly (a : FreshStencilWord n P → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, angularWordPolynomial i.2 * MvPolynomial.C (a i)

theorem fresh_stencil_eval (a : FreshStencilWord n P → ℝ) (x : X) :
    MvPolynomial.eval (fun i => x i) (freshStencilPoly a) =
      ∑ i, freshStencilValue x i * a i := by
  simp only [freshStencilPoly,map_sum,map_mul,angularWordPolynomial_eval,
    MvPolynomial.eval_C,freshStencilValue]

theorem fresh_stencil_image_exists (n P : ℕ) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin n)))
      (a : EuclideanSpace ℝ (Fin n) → FreshStencilWord n P → ℝ),
      ∀ (y : EuclideanSpace ℝ (Fin n)) (k : ℕ), k ≤ P → ∀ word : Fin k → Fin n,
        (∏ l, y (word l)) =
          ∑ u ∈ S, MvPolynomial.eval (fun i => y i) (freshStencilPoly (a u)) *
            (∏ l, u (word l)) := by
  obtain ⟨S,a,e⟩ :=
    fresh_stencil_image (freshStencilValue (n:=n) (P:=P))
  refine ⟨S,a,?_⟩
  intro y k hk word
  let i : FreshStencilWord n P := ⟨⟨k,Nat.lt_succ_of_le hk⟩,word⟩
  have h := congrFun (e y) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simp only [fresh_stencil_eval]
  exact h

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

theorem fresh_stencil_taylor (S : Finset X) (a : X → FreshStencilWord n P → ℝ)
    (moments : ∀ (y : X) (k : ℕ), k ≤ P → ∀ word : Fin k → Fin n,
        (∏ l, y (word l)) =
          ∑ u ∈ S, MvPolynomial.eval (fun i => y i) (freshStencilPoly (a u)) *
            (∏ l, u (word l)))
    (F : X → B) (x : X) (d : ℝ) (y : X) :
    frechetTaylor F P x (d • y) =
      ∑ u ∈ S, MvPolynomial.eval (fun i => y i) (freshStencilPoly (a u)) •
        frechetTaylor F P x (d • u) := by
  let lag := fun u => MvPolynomial.eval (fun i => y i) (freshStencilPoly (a u))
  have diagonal (k : ℕ) (hk : k ≤ P) (L : X [×k]→L[ℝ] B) :
      L (fun _ => y) = ∑ u ∈ S, lag u • L (fun _ => u) := by
    let coeff := fun word : Fin k → Fin n =>
      L (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))
    calc
      _ = ∑ word : Fin k → Fin n, (∏ l, y (word l)) • coeff word :=
          angular_multilinear_expansion L y
      _ = ∑ word : Fin k → Fin n, ∑ u ∈ S,
            lag u • ((∏ l, u (word l)) • coeff word) := by
        apply Finset.sum_congr rfl
        intro word _
        rw [moments y k hk word,Finset.sum_smul]
        exact Finset.sum_congr rfl (fun u _ => (smul_smul _ _ _).symm)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [←Finset.smul_sum]
        exact congrArg (fun z : B => lag u • z) (angular_multilinear_expansion L u).symm
  have scale (k : ℕ) (L : X [×k]→L[ℝ] B) (z : X) :
      L (fun _ => d • z) = d^k • L (fun _ => z) := by
    have h := L.toMultilinearMap.map_smul_univ (fun _ : Fin k => d) (fun _ => z)
    change L (fun _ => d • z) = (∏ _ : Fin k, d) • L (fun _ => z) at h
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  unfold frechetTaylor
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s:=S)]
  apply Finset.sum_congr rfl
  intro k hk
  have kp := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [scale,diagonal k kp,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [scale,smul_comm (d^k) (lag u),smul_comm (k.factorial:ℝ)⁻¹ (lag u)]

private theorem fresh_stencil_poly_bound (a : FreshStencilWord n P → ℝ) (z : X) :
    |MvPolynomial.eval (fun i => z i) (freshStencilPoly a)| ≤
      (∑ i, |a i|)*(1+‖z‖)^P := by
  rw [fresh_stencil_eval,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_comm]
  gcongr
  unfold freshStencilValue
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin i.1.val, (1+‖z‖) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l _ => ?_)
      rw [←Real.norm_eq_abs]
      exact (PiLp.norm_apply_le z (i.2 l)).trans (le_add_of_nonneg_left zero_le_one)
    _ = (1+‖z‖)^i.1.val := by simp
    _ ≤ _ := pow_le_pow_right₀ (by simp) (Nat.le_of_lt_succ i.1.isLt)


def freshStencilWeight (a : FreshStencilWord n P → ℝ) (v : X) : ℝ :=
  MvPolynomial.eval (fun i => v i) (freshStencilPoly a)

def freshStencilCost (S : Finset X) (a : X → FreshStencilWord n P → ℝ) : ℝ :=
  1 + ∑ u ∈ S, (∑ i, |a u i|) * ‖u‖^(P+1)

theorem fresh_stencil_remainder (S : Finset X) (a : X → FreshStencilWord n P → ℝ)
    (moments : ∀ (y : X) (k : ℕ), k ≤ P → ∀ word : Fin k → Fin n,
        (∏ l, y (word l)) =
          ∑ u ∈ S, MvPolynomial.eval (fun i => y i) (freshStencilPoly (a u)) *
            (∏ l, u (word l)))
    (F : X → B) (x : X) (d : ℝ) (y : X) (dp : 0 ≤ d)
    (C : ℝ) (cn : 0 ≤ C) (smooth : ContDiff ℝ ∞ F)
    (cost : ∀ z, ‖iteratedFDeriv ℝ (P+1) F z‖ ≤ C) :
    ‖F (x + d • y) - ∑ u ∈ S, freshStencilWeight (a u) y • F (x + d • u)‖ ≤
      freshStencilCost S a * ((C / (P.factorial:ℝ)) * d^(P+1)) * (1 + ‖y‖)^(P+1) := by
  let R := fun u => F (x + d • u) - frechetTaylor F P x (d • u)
  let A := C / (P.factorial:ℝ) * d^(P+1)
  have an : 0 ≤ A := by dsimp [A]; positivity
  have rem (u : X) : ‖R u‖ ≤ A * ‖u‖^(P+1) := by
    have h := norm_sub_frechetTaylor_le (smooth.of_le (by simp) : ContDiff ℝ (P+1) F) x (d • u) C
      (fun _ _ => cost _)
    apply h.trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg dp,mul_pow]
    dsimp only [A]; exact le_of_eq (by ring)
  have split :
      F (x + d • y) - ∑ u ∈ S, freshStencilWeight (a u) y • F (x + d • u) =
        R y - ∑ u ∈ S, freshStencilWeight (a u) y • R u := by
    simp only [R,smul_sub,Finset.sum_sub_distrib,freshStencilWeight]
    rw [fresh_stencil_taylor S a moments F x d y]
    abel
  rw [split]
  refine (norm_sub_le _ _).trans ?_
  unfold freshStencilCost
  rw [add_mul,add_mul,one_mul,Finset.sum_mul,Finset.sum_mul]
  apply add_le_add
  · exact (rem y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _) an)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro u _
  rw [norm_smul,Real.norm_eq_abs]
  have h := mul_le_mul (fresh_stencil_poly_bound (a u) y) (rem u) (norm_nonneg _)
    (by positivity)
  unfold freshStencilWeight
  apply h.trans
  rw [pow_succ (1 + ‖y‖) P]
  calc
    _ = ((∑ i, |a u i|) * ‖u‖^(P+1) * A * (1+‖y‖)^P) * (1:ℝ) := by ring
    _ ≤ _ := by
      rw [←mul_assoc _ ((1+‖y‖)^P) (1+‖y‖)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg y))
        (by positivity)


theorem fresh_stencil_clearance (S : Finset X) :
    ∃ C > (0:ℝ), ∀ (o x : X) (r d : ℝ), 0 ≤ d → d*C ≤ r/64 →
      x ∈ closedBall o (r/8) → ∀ u ∈ S, x + d • u ∈ closedBall o (9*r/64) := by
  refine ⟨1+∑ u ∈ S, ‖u‖, by positivity,?_⟩
  intro o x r d dp small h u hu
  have price : d*‖u‖ ≤ r/64 := (mul_le_mul_of_nonneg_left
    ((Finset.single_le_sum (f:=fun v => ‖v‖) (fun _ _ => norm_nonneg _) hu).trans
      (le_add_of_nonneg_left zero_le_one)) dp).trans small
  apply mem_closedBall.mpr
  refine (dist_triangle _ x _).trans ?_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg dp]
  linarith only [price,mem_closedBall.mp h]

#print axioms fresh_stencil_image_exists
#print axioms fresh_stencil_taylor
#print axioms fresh_stencil_remainder
#print axioms fresh_stencil_clearance
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
