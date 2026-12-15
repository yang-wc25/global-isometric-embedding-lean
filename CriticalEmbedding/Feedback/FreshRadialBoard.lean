import CriticalEmbedding.Feedback.FreshRadialJetTable

noncomputable section
open Set Filter Metric Function Matrix CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology Matrix ComplexOrder MatrixOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.FreshTable
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open MvPolynomial CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open GlobalEmbedding.Offline GlobalEmbedding.Paper
set_option maxHeartbeats 3150000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "V" => CriticalEmbedding.E n
local notation "Idx" => Fin n
local notation "Poly" => MvPolynomial (Fin n) ℂ
local notation "en" => EuclideanSpace.basisFun (Fin n) ℝ
open scoped ComplexConjugate Matrix.Norms.Elementwise

/-- Only the rank-two image and its finitely many units constrain this
open set. In particular, positivity of the damping is checked later on
the compact set of actual raw marks, not by restricting to an open set of
symmetric matrices in the space of all matrices. -/
def PoleSafe (s : ℕ) (U : Matrix Idx (Fin 2) ℂ) : Prop :=
  (twoColumnGram U).PosDef ∧
   ∀ i ≤ 3*s+n,∀ j ≤ 3*s+n,
     ((i:ℝ)+1)*spectralPlus (gramCross U) (gramDet U) +
       ((j:ℝ)+1)*spectralMinus (gramCross U) (gramDet U) ≠ 0

theorem poleSafe_open {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (s : ℕ) (U : Z → Matrix Idx (Fin 2) ℂ)
    (smooth : ∀ i j,ContDiff ℝ ∞ (fun z => U z i j)) :
    IsOpen {z | PoleSafe s (U z)} := by
  have unit (z : Z) : (twoColumnGram (U z)).PosDef ↔ (twoColumnGram (U z)).det ≠ 0 := by
    have h : (twoColumnGram (U z)).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self (U z)
    rw [h.posDef_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  let V₀ := {z | (twoColumnGram (U z)).PosDef}
  have op : IsOpen V₀ := by
    have entry (j l) : ContDiff ℝ ∞ (fun z => twoColumnGram (U z) j l) := by
      change ContDiff ℝ ∞ (fun z => ∑ i, conj (U z i j) * U z i l)
      exact ContDiff.sum (fun i _ =>
        (Complex.conjCLE.contDiff.comp (smooth i j)).mul (smooth i l))
    have c : Continuous (fun z => (twoColumnGram (U z)).det) := by
      simp only [Matrix.det_fin_two]
      exact (((entry 0 0).mul (entry 1 1)).sub ((entry 0 1).mul (entry 1 0))).continuous
    have e : V₀ = {z | (twoColumnGram (U z)).det ≠ 0} := Set.ext unit
    rw [e]
    exact isOpen_ne_fun c continuous_const
  obtain ⟨sp,sm⟩ := physical_branches_smooth (Ω:=V₀) (U:=U)
    (fun i l => (smooth i l).contDiffOn) (fun z hz => hz)
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have near₀ := op.mem_nhds (show z ∈ V₀ from hz.1)
  have cp := sp.continuousOn.continuousAt near₀
  have cm := sm.continuousOn.continuousAt near₀
  let ix := Fin (3*s+n+1)
  let gap (z:Z) (i j:ix) : ℝ :=
    ((i.val:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z)) +
      ((j.val:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z))
  have avoid : ∀ᶠ y in 𝓝 z, ∀ i j : Fin (3*s+n+1),gap y i j ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    have cc : ContinuousAt (fun y => gap y i l) z :=
      (continuousAt_const.mul cp).add (continuousAt_const.mul cm)
    exact cc.eventually_ne (hz.2 i.val (Nat.le_of_lt_succ i.isLt)
      l.val (Nat.le_of_lt_succ l.isLt))
  filter_upwards [near₀,avoid] with y hy ok
  exact ⟨hy,fun i hi l hl => ok ⟨i,Nat.lt_succ_of_le hi⟩ ⟨l,Nat.lt_succ_of_le hl⟩⟩

/-- The real flight chart is independent of the observer angle, and
the complex pair read after whitening is retained with its own entries.
The unwhitened Hessian and frequency are the first two coordinates. -/
abbrev Board (n : ℕ) (κ : Type*) (s : ℕ) :=
  ((Fin n → Fin n → ℂ) × StrongDual ℝ (CriticalEmbedding.E n)) ×
  ((Fin n → Fin n → ℂ) × (Fin n → κ → Fin n → ℂ) × (Fin n → κ → Fin n → ℂ)) ×
  ((Fin n → κ → ℂ) × (Fin 2 → κ → ℂ) × (Fin n → ℂ) × (Fin n → Fin 2 → ℂ)) ×
  Table n κ s × ℝ

namespace Board
variable {s : ℕ}
local notation "Point" => Board n κ s
def raw (p : Point) : Matrix Idx Idx ℂ := Matrix.of p.1.1
def frequency (p : Point) : StrongDual ℝ V := p.1.2
def H (p : Point) : Matrix Idx Idx ℂ := Matrix.of p.2.1.1
def A (p : Point) (i:Idx) : Matrix κ Idx ℂ := Matrix.of (p.2.1.2.1 i)
def tangent (p : Point) (i:Idx) : Matrix κ Idx ℂ := Matrix.of (p.2.1.2.2 i)
def R (p : Point) : Matrix Idx κ ℂ := Matrix.of p.2.2.1.1
def L (p : Point) : Matrix (Fin 2) κ ℂ := Matrix.of p.2.2.1.2.1
def seed (p : Point) : Idx → ℂ := p.2.2.1.2.2.1
def imagePair (p : Point) : Matrix Idx (Fin 2) ℂ := Matrix.of p.2.2.1.2.2.2
def jets (p : Point) : Table n κ s := p.2.2.2.1
def scale (p : Point) : ℝ := p.2.2.2.2
def rows (n : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] (s : ℕ) :
    List (Board n κ s → Fin n → MvPolynomial (Fin n) ℂ) :=
  materialCoefficients (fun q => chart (H q) (A q) (tangent q) (jets q))
    R L seed 1 imagePair (fun q => (scale q:ℂ)) s
def zone (n : ℕ) (κ : Type*) (s : ℕ) : Set (Board n κ s) :=
  {q | PoleSafe s (imagePair q)}

theorem regular : IsOpen (zone n κ s) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun q => raw q i j) (zone n κ s)) ∧
    ContDiffOn ℝ ∞ frequency (zone n κ s) ∧
    ∀ f ∈ rows n κ s,SmoothColumnOn (zone n κ s) f := by
  let K := zone n κ s
  have im (i j) : ContDiff ℝ ∞ (fun q : Point => imagePair q i j) := by
    simp only [imagePair,Matrix.of_apply]; fun_prop
  refine ⟨poleSafe_open s imagePair im,?_,?_,?_⟩
  · intro i j; simp only [raw,Matrix.of_apply];fun_prop
  · unfold frequency;fun_prop
  refine materialCoefficients_smooth s (fun q:Point => chart (H q) (A q) (tangent q) (jets q))
    R L seed 1 zero_lt_one imagePair (fun q => (scale q:ℂ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s le_rfl
  · intro l _ _ f hf
    refine chart_smooth K H A tangent jets ?_ ?_ ?_ ?_ l f hf
    · intro i j;simp only [H,Matrix.of_apply];fun_prop
    · intro i a j;simp only [A,Matrix.of_apply];fun_prop
    · intro i a j;simp only [tangent,Matrix.of_apply];fun_prop
    · unfold jets;fun_prop
  · intro i a;simp only [R,Matrix.of_apply];fun_prop
  · intro i a;simp only [L,Matrix.of_apply];fun_prop
  · intro i;unfold seed;fun_prop
  · exact fun i a => (im i a).contDiffOn
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (by fun_prop)
  · exact fun q hq => hq.1
  · simpa only [Fintype.card_fin] using
      (show ∀ q ∈ K,∀ i ≤ 3*s+n,∀ j ≤ 3*s+n,
       ((i:ℝ)+1)*spectralPlus (gramCross (imagePair q)) (gramDet (imagePair q)) +
         ((j:ℝ)+1)*spectralMinus (gramCross (imagePair q)) (gramDet (imagePair q)) ≠ 0 from
          fun q hq => hq.2)


/-- Use a literal tuple as the reading lemma's normal form.  Its
arguments are independent of any normal chart or coframe instance. -/
private def pack (s : ℕ) (M₀ : Matrix Idx Idx ℂ) (ξ : StrongDual ℝ V)
    (T₀ : PrimaryStressArrays n κ) (z : V) (R₀ : Matrix Idx κ ℂ)
    (L₀ : Matrix (Fin 2) κ ℂ) (B₀ : Idx → ℂ) (U₀ : Matrix Idx (Fin 2) ℂ)
    (b : ℝ) : Board n κ s :=
  ((fun i j => M₀ i j,ξ),
    (fun i j => whitenedHessian M₀ i j,
      fun i a l => spatialEntries T₀.carrier z i a l,
      fun i a l => T₀.direction i z a l),
    (fun i a => R₀ i a,fun i a => L₀ i a,B₀,fun i a => U₀ i a),
    pay s T₀ z b,b)

private theorem pack_read (s : ℕ) (M₀ : Matrix Idx Idx ℂ) (ξ : StrongDual ℝ V)
    (T₀ : PrimaryStressArrays n κ) (z : V) (R₀ : Matrix Idx κ ℂ)
    (L₀ : Matrix (Fin 2) κ ℂ) (B₀ : Idx → ℂ) (U₀ : Matrix Idx (Fin 2) ℂ)
    (b : ℝ) (M₁ : Matrix κ Idx ℂ) :
    let u := pack s M₀ ξ T₀ z R₀ L₀ B₀ U₀ b
    (rows n κ s).map (fun f => f u) =
      normalizeHistory (b:ℂ) (transportCoefficients (T₀.operators 1 (whitenedHessian M₀) z)
        M₁ L₀ B₀ 1 U₀ s R₀) := by
  intro u
  unfold rows
  rw [materialCoefficients_eval]
  exact chart_normalized s T₀ z b (whitenedHessian M₀) R₀ M₁ L₀ B₀ U₀

section Prepay
open Manifold IsManifold Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
local notation "Y" => CriticalEmbedding.E (criticalDim n)
variable {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ:ℝ}
    {N:NormalMeanChart S k F e σ} {o : CriticalEmbedding.E n} {c:KernelAtlasChart N.row (N.row o).ker o}
    (T:OrdinaryRecursionMaterial N c Z₀) (basis:Module.Basis κ ℝ (N.row o).ker)
    {τ:Type*} [Fintype τ] [DecidableEq τ] (probe:Matrix τ κ ℂ) (cols : Matrix (Fin n) τ ℂ)

/-- Actual coordinate map. An arbitrary address is accepted as input,
while exact reading and membership are used only in the active locus. -/
def point (s:ℕ) (p:Z₀) (W:V≃L[ℝ]V) (b:ℝ) : Board n κ s :=
  let T₀ := (T.arrays basis p).inCoframe W (nativeRoot (T.hessian p))
  let z := W (T.center p)
  pack s (T.hessian p) (T.frequency p) T₀ z (OrdinaryRecursionMaterial.sectionAt T basis probe cols p)
    (T.left basis p) (nativeRightColumn (T.rightMark p)) (T.projected basis p) b

theorem read (s:ℕ) (p:Z₀) (hp:p∈T.domain) (b:ℝ) :
    let W := T.coframe p hp
    let u := point T basis probe cols s p W b
    raw u = T.hessian p ∧ frequency u = T.frequency p ∧
    (rows n κ s).map (fun f => f u)=normalizeHistory (b:ℂ) (T.history basis probe cols s p hp) ∧
    (rows n κ s).map (fun f => f u)=(T.bufferedRows basis probe cols s).map (fun f => f (p,b)) := by
  intro W u
  have same := pack_read s (T.hessian p) (T.frequency p)
    ((T.arrays basis p).inCoframe W (nativeRoot (T.hessian p))) (W (T.center p))
    (OrdinaryRecursionMaterial.sectionAt T basis probe cols p) (T.left basis p)
    (nativeRightColumn (T.rightMark p)) (T.projected basis p) b (T.symbol basis p)
  exact ⟨rfl,rfl,same,same.trans (T.bufferedRows_read basis probe cols s p hp b).symm⟩

end Prepay
#print axioms read
#print axioms regular
end Board
#print axioms poleSafe_open
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.FreshTable
end
