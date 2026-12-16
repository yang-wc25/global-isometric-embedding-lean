import CriticalEmbedding.Coefficients.NativeCompactStressMarks

/-!
# The perturbed unit kernel and its finite local tests

A surjective row of positive nullity has a unit-energy kernel element.
For compact base data, bounded perturbations of the row and its jet
give a compact graph of all such elements. A finite set of tests that
covers one fiber works throughout a common open neighborhood.
-/

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module Manifold
open scoped Classical BigOperators ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

theorem native_paid_jet_cell_bounds
    {X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup N] [NormedSpace ℝ N]
    (ρ δ K Q : ℝ) (hρ : 0<ρ) (hδ : 0<δ) (hK : 0≤K) (hQ : 0≤Q) :
    let ζ := min ρ δ
    let η := ζ/16
    let limitE := ζ/(8*(K+1))
    let limitTau := limitE/(Q+1)
    0<η ∧ 0<limitE ∧ 0<limitTau ∧
    ∀ (e τ : ℝ), 0≤τ → e≤limitE → τ≤limitTau →
    ∀ (Test : X→S→L[ℝ] N) (y:X) (C:S→L[ℝ] N) (D:X→L[ℝ] S→L[ℝ] N),
      Dist.dist (Test y,fderiv ℝ Test y) (C,D)<4*η+K*(e+τ*Q) →
      ‖Test y-C‖<min ρ δ ∧ ‖fderiv ℝ Test y-D‖<ρ := by
  intro ζ η limitE limitTau
  have hz : 0<ζ := lt_min hρ hδ
  have dk : 0<8*(K+1) := by positivity
  have dq : 0<Q+1 := by linarith
  have hePos : 0<limitE := div_pos hz dk
  refine ⟨div_pos hz (by norm_num),hePos,div_pos hePos dq,?_⟩
  intro e τ ht he hτ Test y C D err
  have tbound : τ*Q ≤ limitE :=
    (mul_le_mul_of_nonneg_left (show Q≤Q+1 by linarith) ht).trans ((le_div_iff₀ dq).mp hτ)
  have errSum : e+τ*Q≤2*limitE := by linarith only [he,tbound]
  have mulEq : limitE*(8*(K+1))=ζ := div_mul_cancel₀ _ dk.ne'
  have small : 4*η+K*(e+τ*Q)≤ζ := by
    change 4*(ζ/16)+K*(e+τ*Q)≤ζ
    nlinarith only [mulEq,hePos.le,hz.le,mul_le_mul_of_nonneg_left errSum hK]
  have both := err.trans_le small
  rw [Prod.dist_eq] at both
  exact ⟨by simpa only [dist_eq_norm] using (le_max_left _ _).trans_lt both,
    by simpa only [dist_eq_norm] using ((le_max_right _ _).trans_lt both).trans_le (min_le_left ρ δ)⟩

#print axioms native_paid_jet_cell_bounds

theorem native_actual_unit_kernel_nonempty
    {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (A : S →L[ℝ] N) (onto : Function.Surjective A) {n : ℕ}
    (dim : Module.finrank ℝ S = Module.finrank ℝ N + n) (hn : 0<n)
    (E : S→ℝ) (pos : ∀ v:S,v≠0 → 0<E v)
    (scale : ∀ v:S, ∀ s:ℝ, E (s • v)=s*s*E v) :
    ∃ v:S,v∈A.ker ∧ E v=1 := by
  let L := A.toLinearMap
  have rank := L.finrank_range_add_finrank_ker
  have top : L.range=⊤ := LinearMap.range_eq_top.mpr onto
  have dimR : Module.finrank ℝ L.range=Module.finrank ℝ N := by simp [top]
  rw [dimR,dim] at rank
  have hk : 0<Module.finrank ℝ L.ker := by omega
  obtain ⟨u,hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=ℝ) (M:=L.ker)).mp hk
  have uv : (u:S)≠0 := fun h => hu (Subtype.ext h)
  have hE := pos (u:S) uv
  have hnz := (Real.sqrt_pos.mpr hE).ne'
  have sq := Real.sq_sqrt hE.le
  refine ⟨(Real.sqrt (E (u:S)))⁻¹ • (u:S),L.ker.smul_mem _ u.property,?_⟩
  rw [scale]
  calc
    _ = ((Real.sqrt (E (u:S)))⁻¹)^2 * (Real.sqrt (E (u:S)))^2 := by
      rw [pow_two ((Real.sqrt (E (u:S)))⁻¹),sq]
    _ = 1 := by rw [←mul_pow,inv_mul_cancel₀ hnz,one_pow]

#print axioms native_actual_unit_kernel_nonempty

theorem native_common_menu_window_of_compact_tests
    {X S ι : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace S]
    {B : Set (X×S)} (compact : IsCompact B) (x : X)
    (V : ι → Set X) (openV : ∀ i, IsOpen (V i))
    (U : ι → Set (X×S)) (openU : ∀ i, IsOpen (U i))
    (hit : ∀ z∈B,z.1=x → ∃ i,x∈V i ∧ z∈U i) :
    ∃ (I : Finset {i : ι // x∈V i}) (O : Set X),IsOpen O ∧ x∈O ∧
      (∀ l : ↥I,O⊆V l.val.val) ∧ ∀ z∈B,z.1∈O → ∃ l : ↥I,z∈U l.val.val := by
  classical
  let fiber := B ∩ Prod.fst ⁻¹' ({x} : Set X)
  have cf : IsCompact fiber := compact.inter_right (isClosed_singleton.preimage continuous_fst)
  have covered : fiber⊆⋃ i : {i : ι // x∈V i},U i.val := by
    intro z hz
    obtain ⟨i,hx,hz'⟩ := hit z hz.1 hz.2
    exact mem_iUnion.mpr ⟨⟨i,hx⟩,hz'⟩
  obtain ⟨I,covI⟩ := cf.elim_finite_subcover (fun i : {i : ι // x∈V i} => U i.val)
    (fun i => openU i.val) covered
  let W := ⋃ l : ↥I,U l.val.val
  have ow : IsOpen W := isOpen_iUnion (fun l : ↥I => openU l.val.val)
  have inW : fiber⊆W := by
    intro z hz
    obtain ⟨i,h⟩ := mem_iUnion.mp (covI hz)
    obtain ⟨hi,hu⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hu⟩
  let bad := Prod.fst '' (B ∩ Wᶜ)
  have closed : IsClosed bad := ((compact.inter_right ow.isClosed_compl).image continuous_fst).isClosed
  have safe : x∉bad := by
    rintro ⟨z,⟨hb,off⟩,eq⟩
    exact off (inW ⟨hb,eq⟩)
  let O := badᶜ ∩ ⋂ l : ↥I,V l.val.val
  refine ⟨I,O,closed.isOpen_compl.inter (isOpen_iInter_of_finite (fun l : ↥I => openV l.val.val)),
    ⟨safe,mem_iInter.mpr (fun l => l.val.property)⟩,?_,?_⟩
  · intro l y hy
    exact mem_iInter.mp hy.2 l
  · intro z hb hz
    have hzW : z∈W := by
      by_contra off
      exact hz.1 ⟨z,⟨hb,off⟩,rfl⟩
    exact mem_iUnion.mp hzW

#print axioms native_common_menu_window_of_compact_tests

theorem native_early_perturbed_unit_graph
    {X V S N : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (K : Set X) (compact : IsCompact K) (C : X→S→L[ℝ]N)
    (D₁ : X→V→L[ℝ]S→L[ℝ]N) (hc : ContinuousOn C K) (hd : ContinuousOn D₁ K)
    (E₀ : ↥K×S→ℝ) (ce : Continuous E₀) (positive : ∀ k v,v≠0→0<E₀ (k,v))
    (scale : ∀ k v (t:ℝ),E₀ (k,t•v)=t*t*E₀ (k,v)) (r : ℝ) :
    IsCompact {p : (X×S)×((S→L[ℝ]N)×(V→L[ℝ]S→L[ℝ]N)) |
      ∃ hk : p.1.1∈K,E₀ (⟨p.1.1,hk⟩,p.1.2)=1 ∧ p.2.1 p.1.2=0 ∧
        ‖p.2.1-C p.1.1‖≤r ∧ ‖p.2.2-D₁ p.1.1‖≤r} := by
  classical
  letI : CompactSpace (↥K) := isCompact_iff_compactSpace.mp compact
  let A := S→L[ℝ]N
  let B := V→L[ℝ]A
  let T := (↥K×S)×(A×B)
  let first := fun w:T => C w.1.1.val+w.2.1
  let next := fun w:T => D₁ w.1.1.val+w.2.2
  have c₀ : Continuous (fun k:↥K => C k.val) := continuousOn_iff_continuous_restrict.mp hc
  have d₀ : Continuous (fun k:↥K => D₁ k.val) := continuousOn_iff_continuous_restrict.mp hd
  have cf : Continuous first := (c₀.comp (continuous_fst.comp continuous_fst)).add (continuous_fst.comp continuous_snd)
  have cn : Continuous next := (d₀.comp (continuous_fst.comp continuous_fst)).add (continuous_snd.comp continuous_snd)
  let read := fun w:T => ((w.1.1.val,w.1.2),(first w,next w))
  have cr : Continuous read := ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_fst)).prodMk (cf.prodMk cn)
  let box := ({p:↥K×S | E₀ p=1} ×ˢ (Metric.closedBall (0:A) r ×ˢ Metric.closedBall (0:B) r)) ∩
    {w:T | first w w.1.2=0}
  have cb : IsCompact box := ((CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.compact_energy_shell
    E₀ ce positive scale).prod ((isCompact_closedBall (0:A) r).prod (isCompact_closedBall (0:B) r))).inter_right
      (isClosed_eq (cf.clm_apply (continuous_snd.comp continuous_fst)) continuous_const)
  convert cb.image cr using 1
  ext p
  constructor
  · rintro ⟨hk,unit,ker,hf,hj⟩
    have qf : C p.1.1+(p.2.1-C p.1.1)=p.2.1 := by abel
    have qj : D₁ p.1.1+(p.2.2-D₁ p.1.1)=p.2.2 := by abel
    refine ⟨((⟨p.1.1,hk⟩,p.1.2),(p.2.1-C p.1.1,p.2.2-D₁ p.1.1)),⟨⟨unit,?_,?_⟩,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hf
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hj
    · simpa only [first,qf] using ker
    · simp only [read,first,next,qf,qj]
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w.1.1.property,hw.1.1,hw.2,?_,?_⟩
    · change ‖(C w.1.1.val+w.2.1)-C w.1.1.val‖≤r
      rw [show (C w.1.1.val+w.2.1)-C w.1.1.val=w.2.1 by abel]
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1.2.1
    · change ‖(D₁ w.1.1.val+w.2.2)-D₁ w.1.1.val‖≤r
      rw [show (D₁ w.1.1.val+w.2.2)-D₁ w.1.1.val=w.2.2 by abel]
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1.2.2

#print axioms native_early_perturbed_unit_graph

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
