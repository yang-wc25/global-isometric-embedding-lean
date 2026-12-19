import CriticalEmbedding.Foundations.Target
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth global representatives of inverse chart germs on compact sets. -/

noncomputable section
open Set Function Filter Manifold IsManifold
open scoped ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

/-- The inverse chart near a target point agrees with a global smooth
map. A radial cutoff keeps the entire auxiliary image in the chart. -/
theorem native_chart_base_on_ball (c : M) (a : Model)
    (ha : a∈(extChartAt IM c).target) :
    ∃ l>0,∃ base : Model→M, ContMDiff IM IM ∞ base ∧
      EqOn base (extChartAt IM c).symm (Metric.ball a l) := by
  obtain ⟨r,hr,inside⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I:=IM) c) a ha
  let b : ContDiffBump a := ⟨r/3,2*r/3,by linarith only [hr],by linarith only [hr]⟩
  let Φ := fun t : Model => a+b t • (t-a)
  have bump : ContDiff ℝ ∞ (fun t : Model => b t) := b.contDiff
  have reg : ContDiff ℝ ∞ Φ := contDiff_const.add (bump.smul (contDiff_id.sub contDiff_const))
  have image (t : Model) : Φ t ∈ (extChartAt IM c).target := by
    apply inside
    have off : Φ t-a=b t • (t-a) := by change a+b t • (t-a)-a=_; abel
    change Dist.dist (Φ t) a<r
    rw [dist_eq_norm,off,norm_smul,Real.norm_eq_abs,abs_of_nonneg (b.nonneg' t)]
    by_cases «near» : ‖t-a‖<r
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt «near»
    · have out : b.rOut≤Dist.dist t a := by
        rw [dist_eq_norm]; change 2*r/3≤‖t-a‖; linarith only [le_of_not_gt «near»,hr]
      rw [b.zero_of_le_dist out,zero_mul]
      exact hr
  refine ⟨b.rIn,b.rIn_pos,(extChartAt IM c).symm ∘ Φ,
    (contMDiffOn_extChartAt_symm (I:=IM) c).comp_contMDiff reg.contMDiff image,?_⟩
  intro t ht
  have one : b t=1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  change (extChartAt IM c).symm (a+b t • (t-a))=(extChartAt IM c).symm t
  rw [one,one_smul]
  exact congrArg (extChartAt IM c).symm (by abel)

/-- Choose finitely many globally defined inverse charts with exact
germs over a compact family. The closed pieces are allowed to overlap. -/
theorem native_compact_chart_pieces
    {X : Type*} [TopologicalSpace X] (K : Set X) (hk : IsCompact K)
    (a : X→Model) (ca : Continuous a)
    (c : M) (target : ∀ x∈K,a x∈(extChartAt IM c).target) :
    ∃ I : Finset (↥K), ∃ C : (l : ↥I) → Set X, ∃ base : (l : ↥I) → Model→M,
      (∀ l,IsCompact (C l) ∧ C l ⊆ K ∧ ContMDiff IM IM ∞ (base l) ∧
        ∀ x∈C l, base l =ᶠ[𝓝 (a x)] (extChartAt IM c).symm) ∧
      ∀ x∈K,∃ l,x∈C l := by
  classical
  let _ : CompactSpace (↥K) := isCompact_iff_compactSpace.mp hk
  choose r hr b hb agree using fun k : K => native_chart_base_on_ball c (a k.val) (target k.val k.property)
  let U := fun k : K => (fun s : K => a s.val) ⁻¹' Metric.ball (a k.val) (r k/2)
  have op (k : K) : IsOpen (U k) := Metric.isOpen_ball.preimage (ca.comp continuous_subtype_val)
  have mid (k : K) : k∈U k := Metric.mem_ball_self (half_pos (hr k))
  obtain ⟨I,cv⟩ := isCompact_univ.elim_finite_subcover U op
    (show (univ:Set K)⊆⋃ k,U k from fun k _ => mem_iUnion.mpr ⟨k,mid k⟩)
  let C := fun l : ↥I => K ∩ a ⁻¹' Metric.closedBall (a l.val.val) (r l.val/2)
  refine ⟨I,C,fun l => b l.val,?_,?_⟩
  · intro l
    refine ⟨hk.inter_right (Metric.isClosed_closedBall.preimage ca),inter_subset_left,hb _,?_⟩
    intro x hx
    have inside : a x∈Metric.ball (a l.val.val) (r l.val) :=
      Metric.closedBall_subset_ball (half_lt_self (hr l.val)) hx.2
    exact (agree l.val).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds inside)
  · intro x hx
    obtain ⟨k,h⟩ := mem_iUnion.mp (cv (Set.mem_univ (⟨x,hx⟩:K)))
    obtain ⟨hkI,hxU⟩ := mem_iUnion.mp h
    exact ⟨⟨k,hkI⟩,hx,Metric.ball_subset_closedBall hxU⟩

#print axioms native_chart_base_on_ball
#print axioms native_compact_chart_pieces

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
