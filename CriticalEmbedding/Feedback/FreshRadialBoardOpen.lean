import CriticalEmbedding.Feedback.FreshRadialBoardCompact
import CriticalEmbedding.Feedback.FreshRadialKernelRoom

noncomputable section
open Set Filter Metric Function Matrix CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology Matrix ComplexOrder MatrixOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.FreshTable
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open GlobalEmbedding.Offline GlobalEmbedding.Paper
set_option maxHeartbeats 3150000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "V" => CriticalEmbedding.E n
local notation "Idx" => Fin n
local notation "Poly" => MvPolynomial (Fin n) ℂ
local notation "en" => EuclideanSpace.basisFun (Fin n) ℝ
open scoped ComplexConjugate Matrix.Norms.Elementwise
set_option synthInstance.maxSize 1700
namespace Board
variable {s : ℕ}
local notation "Point" => Board n κ s
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The actual Hessian is symmetric on all marks.  On the full ambient
open set enforce symmetry by a linear projection, not as a codimension
constraint on the domain of differentiability. -/
def paired (q : Point) : Mat := fun i j => (raw q i j+raw q j i)/2

theorem paired_symm (q : Point) : (paired q).transpose = paired q := by
  apply Matrix.ext; intro i j
  simp only [paired,Matrix.transpose_apply,add_comm]

theorem paired_eq (q : Point) (h : (raw q).transpose=raw q) : paired q = raw q := by
  apply Matrix.ext; intro i j
  have e : raw q j i = raw q i j := congrArg (fun T => T i j) h
  change (raw q i j + raw q j i)/2 = _
  rw [e]
  ring

private theorem matrix_open {Z : Type*} [TopologicalSpace Z]
    (A : Z → Mat) (regular : ∀i j, Continuous (fun q => A q i j))
    (symm : ∀q, (A q).IsHermitian) : IsOpen {q | (A q).PosDef} := by
  let S := sphere (0:Idx → ℂ) 1
  let read := fun p : Z × (Idx → ℂ) => (star p.2 ⬝ᵥ (A p.1 *ᵥ p.2)).re
  have ct : Continuous read := by
    unfold read
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply]
    fun_prop
  have op : IsOpen {p | 0 < read p} := isOpen_lt continuous_const ct
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have positive : (A q).PosDef := hq
  have sub : ({q}:Set Z) ×ˢ S ⊆ {p | 0 < read p} := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    have eq : z = q := hz
    subst z
    apply positive.re_dotProduct_pos
    intro zero
    change y = 0 at zero
    have yn : ‖y‖ = 1 := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hy
    rw [zero,norm_zero] at yn
    exact zero_ne_one yn
  obtain ⟨O,W,oo,_,here,covers,good⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) op sub
  refine Filter.mem_of_superset (oo.mem_nhds (here (Set.mem_singleton q))) ?_
  intro z hz
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (symm z) ?_
  intro x hx
  have nx := norm_pos_iff.mpr hx
  let y := (‖x‖)⁻¹ • x
  have hy : y ∈ S := by
    rw [show S = sphere (0:Idx → ℂ) 1 from rfl,Metric.mem_sphere,dist_zero_right]
    rw [show y = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr nx),inv_mul_cancel₀ nx.ne']
  have py : 0 < (star y ⬝ᵥ A z *ᵥ y).re := good (show (z,y)∈O ×ˢ W from ⟨hz,covers hy⟩)
  have scaled : star y ⬝ᵥ A z *ᵥ y = (‖x‖⁻¹:ℝ) • (‖x‖⁻¹:ℝ) • (star x ⬝ᵥ A z *ᵥ x) := by
    rw [show y = ‖x‖⁻¹ • x from rfl,star_smul,star_trivial,Matrix.mulVec_smul,
      smul_dotProduct,dotProduct_smul]
  simp only [scaled,Complex.smul_re,smul_eq_mul] at py
  have re : 0 < (star x ⬝ᵥ A z *ᵥ x).re := pos_of_mul_pos_right
    (pos_of_mul_pos_right py (inv_nonneg.mpr nx.le)) (inv_nonneg.mpr nx.le)
  have im := congrArg Complex.im ((symm z).star_dotProduct_mulVec_comm x x)
  simp only [Complex.star_def,Complex.conj_im] at im
  exact RCLike.pos_iff.mpr ⟨re,show (star x ⬝ᵥ A z *ᵥ x).im = 0 by linarith⟩

def liveZone (n:ℕ) (κ:Type*) (s:ℕ) : Set (Board n κ s) :=
  zone n κ s ∩ {q | (phaseImaginaryWeight (paired q)).PosDef}

theorem open_rows : IsOpen (liveZone n κ s) ∧
    (∀ q∈liveZone n κ s, (paired q).transpose=paired q ∧
       (phaseImaginaryWeight (paired q)).PosDef) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun q => paired q i j) (liveZone n κ s)) ∧
    ContDiffOn ℝ ∞ frequency (liveZone n κ s) ∧
    ∀ f ∈ rows n κ s,SmoothColumnOn (liveZone n κ s) f := by
  obtain ⟨op,sh,sf,sr⟩ := regular (n:=n) (κ:=κ) (s:=s)
  have coeff (i j : Idx) : ContDiff ℝ ∞ (fun q : Point => paired q i j) := by
    simp only [paired,raw,Matrix.of_apply]; fun_prop
  have enter : IsOpen {q : Point | (phaseImaginaryWeight (paired q)).PosDef} := by
    apply matrix_open
    · intro i j
      change Continuous (fun q : Point => ((paired q i j).im:ℂ))
      exact Complex.continuous_ofReal.comp (Complex.continuous_im.comp (coeff i j).continuous)
    · intro q
      change (phaseImaginaryWeight (paired q))ᴴ = phaseImaginaryWeight (paired q)
      apply Matrix.ext; intro i j
      change star (((paired q j i).im):ℂ) = (((paired q i j).im):ℂ)
      rw [show paired q j i=paired q i j from congrArg (fun T => T i j) (paired_symm q)]
      simp
  refine ⟨op.inter enter,fun q hq => ⟨paired_symm q,hq.2⟩,
    fun i j => (coeff i j).contDiffOn,sf.mono inter_subset_left,?_⟩
  intro f hf i w
  exact (sr f hf i w).mono inter_subset_left

theorem compact_interior (K : Set Point) (ck : IsCompact K) (sub : K ⊆ zone n κ s)
    (marks : ∀q∈K,(raw q).transpose = raw q ∧ (phaseImaginaryWeight (raw q)).PosDef) :
    ∃ E : Set Point, IsCompact E ∧ K ⊆ interior E ∧ E ⊆ liveZone n κ s := by
  apply exists_compact_between ck open_rows.1
  intro q hq
  refine ⟨sub hq,?_⟩
  change (phaseImaginaryWeight (paired q)).PosDef
  rw [paired_eq q (marks q hq).1]
  exact (marks q hq).2

/-- A single open charged patch for every offset and every segment,
including endpoints. The constants are chosen before its width. -/
theorem open_charge {Z U:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {ψ : U → Z} {Q : Set U} {K : Set Z}
    {C : ℝ} {J : ℕ} {w:{r:ℝ//0<r}} (reg : ∃ L, IsOpen L ∧ Q ⊆ L ∧ ContDiffOn ℝ ∞ ψ L)
    (maps : MapsTo ψ Q (interior K)) (bill : WeightedJetBound J w Q ψ C) :
    ∃ O, IsOpen O ∧ Q ⊆ O ∧ MapsTo ψ O K ∧ ContDiffOn ℝ ∞ ψ O ∧
      WeightedJetBound J w O ψ (C+1) := by
  obtain ⟨L,op,cover,sm⟩ := reg
  let O := {v | v ∈ L ∧ ψ v ∈ interior K ∧
      ∀ i:Fin (J+1), (w:ℝ)^i.val * ‖iteratedFDeriv ℝ i.val ψ v‖ < C+1}
  have opened : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have sa := sm.contDiffAt (op.mem_nhds hv.1)
    have fit : ∀ᶠ t in 𝓝 v, ∀ i:Fin (J+1), (w:ℝ)^i.val * ‖iteratedFDeriv ℝ i.val ψ t‖ < C+1 := by
      apply Filter.eventually_all.mpr
      intro i
      have ca : ContinuousAt (fun t => (w:ℝ)^i.val * ‖iteratedFDeriv ℝ i.val ψ t‖) v :=
        continuousAt_const.mul ((sa.differentiableAt_iteratedFDeriv (m:=i.val)
          (lt_of_lt_of_le (show (i.val : ℕ∞ω) < ↑(i.val+1) by
            exact_mod_cast Nat.lt_succ_self i.val) (by simp))).continuousAt.norm)
      exact ca.eventually (gt_mem_nhds (hv.2.2 i))
    filter_upwards [op.mem_nhds hv.1,
      sa.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hv.2.1),fit]
      with t ht hm hc using ⟨ht,hm,hc⟩
  refine ⟨O,opened,?_,fun t ht => interior_subset ht.2.1,sm.mono (fun t ht => ht.1),
    add_nonneg bill.1 zero_le_one,?_⟩
  · intro v hv
    refine ⟨cover hv,maps hv,?_⟩
    intro i
    have bound : (w:ℝ)^i.val * ‖iteratedFDeriv ℝ i.val ψ v‖ ≤ C := by
      simpa using bill.2 i.val (Nat.le_of_lt_succ i.isLt) v hv
    exact bound.trans_lt (lt_add_one C)
  · intro k hk t ht
    simpa using (ht.2.2 ⟨k,Nat.lt_succ_of_le hk⟩).le

/-- One positive spectrum floor on the entire charged open neighborhood.
Both the radius and this floor follow from the prepaid compact marks, not
from any choice of installation or angular sample. -/
theorem compact_chamber (K : Set Point) (ck : IsCompact K) (sub : K ⊆ zone n κ s)
    (marks : ∀q∈K,(raw q).transpose = raw q ∧ (phaseImaginaryWeight (raw q)).PosDef) :
    ∃ (E : Set Point) (c : ℝ), IsCompact E ∧ K ⊆ interior E ∧ E ⊆ liveZone n κ s ∧
      0 < c ∧ ∀ q ∈ E, ∀ x:Idx → ℂ,
        c*‖x‖^2 ≤ (star x ⬝ᵥ phaseImaginaryWeight (paired q) *ᵥ x).re := by
  obtain ⟨E,hE,uk,subE⟩ := compact_interior K ck sub marks
  let A := fun q : Point => phaseImaginaryWeight (paired q)
  let test := fun p : Point × (Idx → ℂ) => (star p.2 ⬝ᵥ (A p.1 *ᵥ p.2)).re
  have entry (i l : Idx) : Continuous (fun q => A q i l) := by
    change Continuous (fun q : Point => ((paired q i l).im:ℂ))
    simp only [paired,raw,Matrix.of_apply]
    fun_prop
  have ct : Continuous test := by
    unfold test
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply]
    fun_prop
  have cs := hE.prod (isCompact_sphere (0:Idx → ℂ) 1)
  obtain ⟨c,hc,unit⟩ := cs.exists_forall_le' ct.continuousOn (a:=0) (by
    intro p hp
    have live := (open_rows.2.1 p.1 (subE hp.1)).2
    apply live.re_dotProduct_pos
    intro zero
    simpa [zero] using hp.2)
  refine ⟨E,c,hE,uk,subE,hc,?_⟩
  intro q hq x
  by_cases eq : x = 0
  · simp [eq]
  have nx := norm_pos_iff.mpr eq
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ sphere (0:Idx → ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp [y,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr nx.le),nx.ne']
  have read : c ≤ (star y ⬝ᵥ A q *ᵥ y).re := unit (q,y) ⟨hq,hy⟩
  have recover : ‖x‖ • y = x := by simp [y,smul_smul,nx.ne']
  have scaled : (star x ⬝ᵥ A q *ᵥ x).re = ‖x‖^2 * (star y ⬝ᵥ A q *ᵥ y).re := by
    calc
      _ = (star (‖x‖ • y) ⬝ᵥ A q *ᵥ (‖x‖ • y)).re := by rw [recover]
      _ = _ := by
        simp only [star_smul,star_trivial,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
          Complex.smul_re,smul_eq_mul]
        ring
  change c * ‖x‖^2 ≤ (star x ⬝ᵥ A q *ᵥ x).re
  rw [scaled,mul_comm c]
  exact mul_le_mul_of_nonneg_left read (sq_nonneg _)

#print axioms open_rows
#print axioms compact_chamber
#print axioms open_charge
end Board
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.FreshTable
end
