import CriticalEmbedding.Feedback.FreshRadialWidthScale
import CriticalEmbedding.Endpoint.NativeOrdinaryRecursionFamily

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ



variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Polκ" => κ → MvPolynomial (Fin n) ℂ

private theorem freshRadial_zero_seed (P : ℕ → Col → Polκ) (A : Matrix κ (Fin n) ℂ)
    (L₁ : Matrix (Fin 2) κ ℂ) (B : Fin n → ℂ) (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ)
    (R : Matrix (Fin n) κ ℂ) (s : ℕ) {f : Col}
    (mem : f ∈ normalizeHistory ((0:ℝ):ℂ) (transportCoefficients P A L₁ B m U s R)) :
    f = rankOne B 1 ∨ f = 0 := by
  induction s with
  | zero =>
    left
    simpa [transportCoefficients,normalizeHistory] using mem
  | succ s ih =>
    rw [transportCoefficients,normalizeHistory] at mem
    rcases List.mem_cons.mp mem with h | h
    · right
      simpa [transportCoefficients_length] using h
    · exact ih h

/-- No higher Hermite operator, image inverse, divisor bound, graph
chart, installation, order s or inverse width enters the seed fee.
Both its horizontal and its chirp jets are paid together. -/
theorem freshRadial_seed_price (K : Set Z) (compact : IsCompact K)
    (B : Z → Fin n → ℂ) (H : Z → Matrix (Fin n) (Fin n) ℂ)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (fun p => B p i) K)
    (matrix : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) K) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ y : X, ∀ (P : ℕ → Col → Polκ) (A : Matrix κ (Fin n) ℂ)
      (L₁ : Matrix (Fin 2) κ ℂ) (U : Matrix (Fin n) (Fin 2) ℂ) (R : Matrix (Fin n) κ ℂ)
      (s : ℕ), PrimaryColumnJets J 1 (H p) y 0
        (transportCoefficients P A L₁ (B p) 1 U s R) (C*(1+‖y‖)^(3*s+1)) := by
  let seed : Z → Col := fun p => rankOne (B p) 1
  let empty : Z → Col := fun _ => 0
  let data := [seed,empty]
  have reg : ∀ f ∈ data, SmoothColumnOn K f := by
    intro f hf i
    simp only [data,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with h | h
    · subst f
      simpa only [seed,rankOne,MvPolynomial.smul_eq_C_mul] using
        SmoothCoefficientsOn.scale (smooth i)
          (SmoothCoefficientsOn.const (1 : MvPolynomial (Fin n) ℂ))
    · subst f
      exact SmoothCoefficientsOn.const (0 : MvPolynomial (Fin n) ℂ)
  obtain ⟨C,c,est⟩ := compact_column_spatial_jet K compact data H 1 J 0 reg matrix
  refine ⟨C,c,?_⟩
  intro p hp y P A L₁ U R s f hf i
  obtain ⟨g,hg,eg⟩ : ∃ g ∈ data, f = g p := by
    rcases freshRadial_zero_seed P A L₁ (B p) 1 U R s hf with h | h
    · exact ⟨seed,by simp [data],h⟩
    · exact ⟨empty,by simp [data],h⟩
  have grade : RowDegree 0 (g p) := by
    intro j
    simp only [data,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with h | h
    · rw [h]; simp [seed,rankOne]
    · rw [h]; simp [empty]
  have cost := est g hg p hp grade y i
  have cap : C*(1+‖y‖)^(0+1:ℕ) ≤ C*(1+‖y‖)^(3*s+1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by omega)) c
  rw [eg]
  exact ⟨cost.1.increase cap,fun l => (cost.2 l).increase cap⟩

open scoped Matrix.Norms.Elementwise
open Metric OrdinaryRecursionMaterial
local notation "Data" => (Fin n → ℂ) × Matrix (Fin n) (Fin n) ℂ

/-- Compactness is needed only for the *raw* seed and graph Hessian
coordinates. The late width shrinks to pay every other row against the
same early fee; its threshold is explicitly 1/(1+later). -/
theorem freshRadial_history_preprice (K : Set Data) (ck : IsCompact K) (J : ℕ) :
    ∃ price > (0:ℝ),
    ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ} {D₀ : NormalMeanChart S k F e σ}
      {o : X} {c : KernelAtlasChart D₀.row (D₀.row o).ker o}
      (T : OrdinaryRecursionMaterial D₀ c Z) (basis : Module.Basis κ ℝ (D₀.row o).ker)
      {τ : Type*} [Fintype τ] [DecidableEq τ] {probe : Matrix τ κ ℂ}
      {cols : Matrix (Fin n) τ ℂ} (W : T.ImageWindow basis probe cols),
    c.domain ⊆ D₀.domain → Module.finrank ℝ S=Module.finrank ℝ Qn+n →
    ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) D₀.domain →
    (∀ x∈D₀.domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x)) →
    ∀ (s order : ℕ) (U : Set Z), IsCompact U → U ⊆ W.parameters →
    (∀ p∈U,T.Divisors basis s p) →
    (∀ p∈U, (nativeRightColumn (T.rightMark p),whitenedHessian (T.hessian p)) ∈ K) →
    ∃ fee ≥ (0:ℝ), T.BufferCoefficientPrice basis probe cols s order U fee ∧
    ∃ cap > (0:ℝ), ∀ p∈U,∀ hd : p∈T.domain,
      let vs := T.history basis probe cols s p hd
      vs.length=s+1 ∧ CoefficientsVanish (T.operator basis p hd) vs ∧
      ∀ b∈Icc (0:ℝ) cap,∀ y : X,PrimaryColumnJets J 1 (whitenedHessian (T.hessian p)) y b vs
        (price*(1+‖y‖)^(3*s+1)) := by
  have first (i : Fin n) : ContDiffOn ℝ ∞ (fun p : Data => p.1 i) K :=
    (show ContDiff ℝ ∞ (fun p : Data => p.1 i) by fun_prop).contDiffOn
  have second (i j : Fin n) : ContDiffOn ℝ ∞ (fun p : Data => p.2 i j) K := by
    have h : ContDiff ℝ ∞ (fun p : Data => p.2 i j) := by fun_prop
    exact h.contDiffOn
  obtain ⟨A,hA,seed⟩ := freshRadial_seed_price (κ:=κ) K ck Prod.fst Prod.snd first second J
  refine ⟨1+A,by positivity,?_⟩
  intro F e σ D₀ o c T basis τ _ _ probe cols W sub balance smooth imm s order U compact ki avoid marks
  obtain ⟨P,hP,fee,hf,column,rows⟩ := ImageWindow.exists_history_observer_price T basis W sub
    balance smooth imm s J order U compact ki avoid
  refine ⟨fee,hf,column,(1+P)⁻¹,by positivity,?_⟩
  intro p hp hd vs
  have active := rows p hp hd
  refine ⟨active.1,active.2.1,?_⟩
  intro b hb y
  have money : b*(1+P) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 1+P)).mp (by rw [one_div]; exact hb.2)
  have small : b ≤ 1 := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hP : (1:ℝ) ≤ 1+P) hb.1).trans money
  have late := active.2.2.1 1 ⟨zero_le_one,le_rfl⟩ y
  have early := seed _ (marks p hp) y (T.operator basis p hd) (T.symbol basis p)
    (T.left basis p) (T.projected basis p) (sectionAt T basis probe cols p) s
  refine freshRadial_column_scale ⟨hb.1,small⟩ (by positivity) ?_ ?_ late
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one : P ≤ 1+P) hb.1).trans money)
      (le_add_of_nonneg_right hA)) (by positivity)
  · intro f h i
    have basic := early f h i
    have increase : A*(1+‖y‖)^(3*s+1) ≤ (1+A)*(1+‖y‖)^(3*s+1) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    exact ⟨basic.1.increase increase,fun l => (basic.2 l).increase increase⟩

#print axioms freshRadial_seed_price
#print axioms freshRadial_history_preprice
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
