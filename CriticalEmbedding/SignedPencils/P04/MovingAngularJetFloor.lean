import CriticalEmbedding.SignedPencils.P04.MovingHostCoverage
import CriticalEmbedding.SignedPencils.P04.AmbientSpectralDirection
import CriticalEmbedding.NewBatch01.ActualHosts.QuadraticFamilySublevel
import CriticalEmbedding.NewBatch07.Sublevel.ParametricWitness

/-! # Persistence of the same finite tests under changes of the physical shape

Only the angular variable is differentiated. The parameters consist of the
complete shape at the mark and the coefficients of the original homogeneous
quadratic. Compactness keeps the directions, orders and strict floor fixed.
-/

noncomputable section
open Set Filter Module Topology GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch07.Sublevel CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff InnerProductSpace

namespace CriticalEmbedding.SignedPencils.P04

variable {C E Z : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem continuousOn_angular_diagonal {f : C × Z → ℝ} {U : Set (C × Z)}
    {a : ℕ} (hU : IsOpen U) (hf : ContDiffOn ℝ a f U) (v : Z) :
    ContinuousOn (fun z : C × Z => iteratedFDeriv ℝ a (fun w => f (z.1,w)) z.2 (fun _ => v)) U := by
  apply (continuousOn_angular_iteratedDeriv_of_contDiffOn hU hf v).congr
  intro z hz
  let cut := fun x : Z => (z.1,x)
  have hc : ContDiff ℝ ∞ cut := contDiff_const.prodMk contDiff_id
  have hopen : IsOpen (cut ⁻¹' U) := hU.preimage hc.continuous
  have hs := hf.comp (hc.of_le (by simp)).contDiffOn (mapsTo_preimage cut U)
  exact (iteratedDeriv_affineLine_eq_diagonal_of_contDiffOn hopen hs hz v).symm

/-- The finite list and strict constant already obtained on one angular
fiber persist simultaneously for every normalized quadratic and every
point of the compact guard. -/
theorem eventually_same_homogeneous_angular_menu (p₀ : C) (ψ : C × Z → E)
    (K : Set Z) (hK : IsCompact K) (O : Set (C × Z)) (hO : IsOpen O)
    (hKO : ∀ x ∈ K, (p₀,x) ∈ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (menu : Finset (ℕ × Z)) (n : ℕ) (c : ℝ)
    (hfloor : ∀ Q : QuadraticForm ℝ (ℝ × E), homogeneousCoefficientNorm Q = 1 →
      ∀ x ∈ K, ∃ k ∈ menu, k.1 ≤ n ∧
        c < |iteratedFDeriv ℝ k.1 (fun w => Q (1,ψ (p₀,w))) x (fun _ => k.2)|) :
    ∀ᶠ p in 𝓝 p₀, ∀ Q : QuadraticForm ℝ (ℝ × E), homogeneousCoefficientNorm Q = 1 →
      ∀ x ∈ K, ∃ k ∈ menu, k.1 ≤ n ∧
        c < |iteratedFDeriv ℝ k.1 (fun w => Q (1,ψ (p,w))) x (fun _ => k.2)| := by
  let m := finrank ℝ (ℝ × E)
  let χ := homogeneousCoordinateEquiv E
  let Coeff := ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ
  let v := fun z : C × Z => χ (1,ψ z)
  let f := fun z : (Coeff × C) × Z => z.1.1 (fun ij => v (z.1.2,z.2) ij.1 * v (z.1.2,z.2) ij.2)
  let U := (fun z : (Coeff × C) × Z => (z.1.2,z.2)) ⁻¹' O
  have hU : IsOpen U := hO.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hf : ContDiffOn ℝ ∞ f U := by
    intro z hz
    have hσ := ((hψ.contDiffAt (hO.mem_nhds hz)).comp z
      ((contDiff_snd.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd))
    have hv : ContDiffAt ℝ ∞ (fun w : (Coeff × C) × Z => v (w.1.2,w.2)) z :=
      χ.contDiff.contDiffAt.comp z (contDiffAt_const.prodMk hσ)
    have hfeat := contDiffAt_pi.mpr (fun ij : Fin m × Fin m =>
      (contDiffAt_pi.mp hv ij.1).mul (contDiffAt_pi.mp hv ij.2))
    exact (((contDiff_fst.comp contDiff_fst).contDiffAt).clm_apply hfeat).contDiffWithinAt
  let read := fun (k : ℕ × Z) (z : (Coeff × C) × Z) =>
    iteratedFDeriv ℝ k.1 (fun w => f (z.1,w)) z.2 (fun _ => k.2)
  have hread (k : ℕ × Z) : ContinuousOn (read k) U :=
    continuousOn_angular_diagonal (a := k.1) hU (hf.of_le (by simp)) k.2
  let swap := fun z : C × (Coeff × Z) => ((z.2.1,z.1),z.2.2)
  have hswap : Continuous swap := ((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
    (continuous_snd.comp continuous_snd)
  let good := {a : C × (Coeff × Z) | ∃ k ∈ menu, k.1 ≤ n ∧ c < |read k (swap a)|}
  have hval (q : QuadraticForm ℝ (Fin m → ℝ)) (p : C) (w : Z) :
      f ((quadraticCoefficientFunctional q,p),w) = q (χ (1,ψ (p,w))) :=
    quadraticCoefficientFunctional_apply_outer _ _
  let T : Set (Coeff × Z) := quadraticCoefficientSphere m ×ˢ K
  have hT : IsCompact T := (isCompact_quadraticCoefficientSphere m).prod hK
  have hnear : ∀ y ∈ T, ∀ᶠ a : C × (Coeff × Z) in 𝓝 (p₀,y), a ∈ good := by
    rintro ⟨ℓ,x⟩ ⟨⟨hn,q,rfl⟩,hx⟩
    let Q := q.comp χ.toLinearEquiv.toLinearMap
    have hQ : homogeneousCoefficientNorm Q = 1 := by
      have hid : Q.comp χ.symm.toLinearEquiv.toLinearMap = q := by ext w; simp [Q]
      change ‖quadraticCoefficientFunctional (Q.comp χ.symm.toLinearEquiv.toLinearMap)‖ = 1
      rw [hid]
      have hnorm : ‖quadraticCoefficientLinearMap m q‖ = 1 := by simpa using hn
      rw [show quadraticCoefficientLinearMap m q = quadraticCoefficientFunctional q from rfl] at hnorm
      exact hnorm
    obtain ⟨k,hk,hle,hc⟩ := hfloor Q hQ x hx
    have heval (w : Z) : f ((quadraticCoefficientFunctional q,p₀),w) = Q (1,ψ (p₀,w)) :=
      hval q p₀ w
    have hgood : c < |read k (swap (p₀,quadraticCoefficientFunctional q,x))| := by
      simpa only [read,swap,heval] using hc
    have hread₀ : ContinuousAt (read k) (swap (p₀,quadraticCoefficientFunctional q,x)) :=
      (hread k).continuousAt (hU.mem_nhds (hKO x hx))
    have hcomp : ContinuousAt (fun a => read k (swap a)) (p₀,quadraticCoefficientFunctional q,x) :=
      hread₀.comp hswap.continuousAt
    exact (hcomp.abs.eventually (Ioi_mem_nhds hgood)).mono fun z hz => ⟨k,hk,hle,hz⟩
  have huniform := hT.eventually_forall_of_forall_eventually
    (P := fun p y => (p,y) ∈ good) hnear
  filter_upwards [huniform] with p hp
  intro Q hQ x hx
  let q := Q.comp χ.symm.toLinearEquiv.toLinearMap
  have hqnorm : ‖quadraticCoefficientFunctional q‖ = 1 := by
    simpa only [q,χ,m,homogeneousCoefficientNorm] using hQ
  have hq : quadraticCoefficientFunctional q ∈ quadraticCoefficientSphere m :=
    ⟨by simpa using hqnorm,⟨q,rfl⟩⟩
  obtain ⟨k,hk,hle,hc⟩ := hp (quadraticCoefficientFunctional q,x) ⟨hq,hx⟩
  have he (w : Z) : f ((quadraticCoefficientFunctional q,p),w) = Q (1,ψ (p,w)) := by
    rw [hval]
    exact congrArg Q (χ.symm_apply_apply _)
  exact ⟨k,hk,hle,by simpa only [read,swap,he] using hc⟩

variable {V S N P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- At an elected ordinary mark, the original analytic host supplies the
menu. The same model, same directions and same positive threshold detect
all original normalized quadratics for every nearby physical shape on a
single smaller closed ball. Its nodes and transported stress are actual. -/
def MovingOrdinaryQuadraticFloorOn (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (p₀ : P)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (ψ : (S →L[ℝ] N) × Z → P) (z : Z) (rad : ℝ) (menu : Finset (ℕ × Z)) (n : ℕ) (c : ℝ) : Prop :=
        finrank ℝ Z + 5 = finrank ℝ V ∧ ψ (C₀,z) = p₀ ∧ 0 < rad ∧ 0 < c ∧
        ∀ᶠ C : S →L[ℝ] N in 𝓝 C₀, Function.Surjective C ∧ rankQKernelGraph C₀ C σ ∈ C.ker ∧
          (∀ w ∈ Metric.closedBall z rad, ContDiffAt ℝ ∞ ψ (C,w) ∧
            let ξ := chart (1,ψ (C,w))
            finrank ℝ (mixedStressPencil j C ξ).ker = 2 ∧
              0 < sign * mixedStressCovector j ξ ξ (rankQKernelGraph C₀ C σ)) ∧
          ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp chart.toLinearMap) = 1 →
            ∀ w ∈ Metric.closedBall z rad, ∃ k ∈ menu, k.1 ≤ n ∧
              c < |iteratedFDeriv ℝ k.1 (fun t => Q (chart (1,ψ (C,t)))) w (fun _ => k.2)|

def MovingOrdinaryQuadraticFloor (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (p₀ : P) : Prop :=
  ∃ d : ℕ,
      let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
      ∃ ψ : (S →L[ℝ] N) × Z → P, ∃ z : Z, ∃ rad : ℝ, ∃ menu : Finset (ℕ × Z), ∃ n : ℕ, ∃ c : ℝ,
        MovingOrdinaryQuadraticFloorOn j C₀ chart σ sign p₀ ψ z rad menu n c

theorem exists_covering_moving_ordinary_quadratic_floor (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (hC : Function.Surjective C₀) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (p₀ : P)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ (chart (1,p₀)))).comp
      ((mixedStressRieszPencil j C₀).comp (chart.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ P)))))
    (hhost : AmbientOrdinaryJetHost r j C₀ chart σ sign p₀) :
    ∃ d : ℕ,
      let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
      ∃ ψ : (S →L[ℝ] N) × Z → P, ∃ z : Z, ∃ rad : ℝ, ∃ menu : Finset (ℕ × Z), ∃ n : ℕ, ∃ c : ℝ,
        MovingOrdinaryQuadraticFloorOn j C₀ chart σ sign p₀ ψ z rad menu n c ∧
        ∃ coord : (S →L[ℝ] N) × P → Z, coord (C₀,p₀) = z ∧ ContinuousAt coord (C₀,p₀) ∧
          ∀ᶠ v in 𝓝 (C₀,p₀), finrank ℝ (mixedStressPencil j v.1 (chart (1,v.2))).ker = 2 →
            ψ (v.1,coord v) = v.2 := by
  obtain ⟨d,H,z,rad,menu,n,c,hsize,hrad,hz,hmark,hcompact,hsub,ha,hsign,hc,hfloor⟩ := hhost
  let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
  let src := fun w : Z => (H w).val
  obtain ⟨θ,hθ₀,hθ⟩ := exists_moving_angular_host j C₀ hC chart p₀ hn
  let ψ := fun a : (S →L[ℝ] N) × Z => θ (a.1,src a.2)
  have hsrc : ContinuousAt src z := (ha z hz).continuousAt
  have href : ∀ᶠ w in 𝓝 z, θ (C₀,src w) = src w :=
    hsrc.tendsto.eventually (hmark.symm ▸ hθ₀)
  have hcen : ψ (C₀,z) = p₀ := href.self_of_nhds.trans hmark
  let lift := fun a : (S →L[ℝ] N) × Z => (a.1,src a.2)
  have hlift : Tendsto lift (𝓝 (C₀,z)) (𝓝 (C₀,p₀)) := by
    have hsnd : Tendsto (Prod.snd : (S →L[ℝ] N) × Z → Z) (𝓝 (C₀,z)) (𝓝 z) :=
      continuous_snd.tendsto _
    have hfst : Tendsto (Prod.fst : (S →L[ℝ] N) × Z → (S →L[ℝ] N)) (𝓝 (C₀,z)) (𝓝 C₀) :=
      continuous_fst.tendsto _
    have hs := hsrc.tendsto.comp hsnd
    rw [← show src z = p₀ from hmark]
    exact hfst.prodMk_nhds hs
  have hG := hlift.eventually hθ
  have hzsrc : ∀ᶠ a : (S →L[ℝ] N) × Z in 𝓝 (C₀,z), a.2 ∈ H.source :=
    continuous_snd.continuousAt.eventually (H.open_source.mem_nhds hz)
  have hψ := (hG.and hzsrc).mono fun a h => (show ContDiffAt ℝ ∞ ψ a from
    h.1.2.1.comp a (contDiffAt_fst.prodMk ((ha a.2 h.2).contDiffAt.comp a contDiffAt_snd)))
  let ξ := fun a : (S →L[ℝ] N) × Z => chart (1,ψ a)
  have hξ : ContDiffAt ℝ ∞ ξ (C₀,z) := chart.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk hψ.self_of_nhds)
  have hi₀ : (rankQBlockA C₀ C₀).IsInvertible := by rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hτ₀ : ContDiffAt ℝ ∞ (fun C => rankQKernelGraph C₀ C σ) C₀ :=
    (schur_graphs_smooth_at_pivot C₀ C₀ hi₀).1.clm_apply contDiffAt_const
  have hτ : ContDiffAt ℝ ∞ (fun a : (S →L[ℝ] N) × Z => rankQKernelGraph C₀ a.1 σ) (C₀,z) :=
    ContDiffAt.comp (f := (Prod.fst : (S →L[ℝ] N) × Z → (S →L[ℝ] N)))
      (g := fun C : S →L[ℝ] N => rankQKernelGraph C₀ C σ) (C₀,z) hτ₀ contDiffAt_fst
  have hscore : ContinuousAt (fun a : (S →L[ℝ] N) × Z =>
      sign * mixedStressCovector j (ξ a) (ξ a) (rankQKernelGraph C₀ a.1 σ)) (C₀,z) :=
    continuousAt_const.mul ((((ambientMixedAngularPencil j).continuous.continuousAt.comp hξ.continuousAt).clm_apply
      hξ.continuousAt).clm_apply hτ.continuousAt)
  have hpos := hscore.eventually (Ioi_mem_nhds (show 0 < sign * mixedStressCovector j
    (ξ (C₀,z)) (ξ (C₀,z)) (rankQKernelGraph C₀ C₀ σ) by
      simpa only [ξ,hcen,openedKernelGraph_self,← hmark,mixedStressPencil_apply,mixedStressCovector_apply]
        using hsign z (Metric.mem_closedBall_self hrad.le)))
  have hgood := hG.and (hψ.and hpos)
  rw [nhds_prod_eq] at hgood
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hgood
  obtain ⟨ε,hε,hεA⟩ := Metric.mem_nhds_iff.mp hA
  let same := {w : Z | ∀ᶠ t in 𝓝 w, θ (C₀,src t) = src t}
  have hsame : same ∈ 𝓝 z := eventually_eventually_nhds.mpr href
  have hBsame : B ∩ same ∈ 𝓝 z := inter_mem hB hsame
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.mp hBsame
  let rad' := min δ rad / 2
  have hrad' : 0 < rad' := half_pos (lt_min hδ hrad)
  have hlt : rad' < δ := (half_lt_self (lt_min hδ hrad)).trans_le (min_le_left _ _)
  have hle : rad' ≤ rad := (half_le_self (lt_min hδ hrad).le).trans (min_le_right _ _)
  let K := Metric.closedBall z rad'
  let O := Metric.ball C₀ ε ×ˢ Metric.ball z δ
  have hKball (w : Z) (hw : w ∈ K) : w ∈ Metric.ball z δ :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt hlt)
  have hO : IsOpen O := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hψO : ContDiffOn ℝ ∞ ψ O := fun a ha => (hAB ⟨hεA ha.1,(hδB ha.2).1⟩).2.1.contDiffWithinAt
  have hfloor' (Q : QuadraticForm ℝ (ℝ × P)) (hQ : homogeneousCoefficientNorm Q = 1) (w : Z) (hw : w ∈ K) :
      ∃ k ∈ menu, k.1 ≤ n ∧ c < |iteratedFDeriv ℝ k.1 (fun t => Q (1,ψ (C₀,t))) w (fun _ => k.2)| := by
    let q := Q.comp chart.symm.toLinearMap
    have hq : q.comp chart.toLinearMap = Q := by ext v; simp [q]
    obtain ⟨k,hk,hn,hl⟩ := hfloor q (by simpa only [hq] using hQ)
      w (Metric.closedBall_subset_closedBall hle hw)
    have he : (fun t => Q (1,ψ (C₀,t))) =ᶠ[𝓝 w] (fun t => q (chart (1,src t))) := by
      have hrefw : ∀ᶠ t in 𝓝 w, θ (C₀,src t) = src t := (hδB (hKball w hw)).2
      filter_upwards [hrefw] with t ht
      change Q (1,θ (C₀,src t)) = Q (chart.symm (chart (1,src t)))
      rw [ht,chart.symm_apply_apply]
    exact ⟨k,hk,hn,by rw [(he.iteratedFDeriv (𝕜 := ℝ) k.1).self_of_nhds]; exact hl⟩
  have hmenu := eventually_same_homogeneous_angular_menu C₀ ψ K (isCompact_closedBall _ _) O hO
    (fun w hw => ⟨Metric.mem_ball_self hε,hKball w hw⟩) hψO menu n c hfloor'
  have hpiv := ((rankQBlockA_contDiff C₀).continuous.continuousAt (x := C₀)).eventually hi₀.eventually_nhds
  have hcover : ∃ coord : (S →L[ℝ] N) × P → Z, coord (C₀,p₀) = z ∧ ContinuousAt coord (C₀,p₀) ∧
      ∀ᶠ v in 𝓝 (C₀,p₀), finrank ℝ (mixedStressPencil j v.1 (chart (1,v.2))).ker = 2 →
        ψ (v.1,coord v) = v.2 := by
    let nodes := fun C : S →L[ℝ] N => {p : P | finrank ℝ (mixedStressPencil j C (chart (1,p))).ker = 2}
    have hnode : ∀ᶠ v in 𝓝 (C₀,p₀), θ v ∈ nodes v.1 ↔ v.2 ∈ nodes C₀ := by
      filter_upwards [hθ] with v hv
      change (_ = 2 ↔ _ = 2)
      rw [hv.2.2.2]
    have hh := moving_host_continuous_coordinates θ nodes C₀ H z hz (by simpa only [hmark] using hθ₀)
      (by simpa only [hmark] using hθ.self_of_nhds.2.1)
      (by simpa only [hmark] using hnode)
    simpa only [hmark,nodes,Set.mem_setOf_eq,ψ,src] using hh
  refine ⟨d,ψ,z,rad',menu,n,c,⟨hsize,hcen,hrad',hc,?_⟩,hcover⟩
  filter_upwards [Metric.ball_mem_nhds C₀ hε,hmenu,hpiv] with C hCb hmenu hpiv
  have hg (w : Z) (hw : w ∈ K) := hAB ⟨hεA hCb,(hδB (hKball w hw)).1⟩
  have hzK : z ∈ K := Metric.mem_closedBall_self hrad'.le
  refine ⟨(hg z hzK).1.1,?_,?_,?_⟩
  · rw [← shape_kernel_graph_range C₀ C hC hpiv]; exact ⟨σ,rfl⟩
  · intro w hw
    exact ⟨(hg w hw).2.1,(hg w hw).1.2.2.2.trans (H w).property,(hg w hw).2.2⟩
  · intro Q hQ w hw
    exact hmenu (Q.comp chart.toLinearMap) hQ w hw

theorem exists_moving_ordinary_quadratic_floor (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (hC : Function.Surjective C₀) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (p₀ : P)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ (chart (1,p₀)))).comp
      ((mixedStressRieszPencil j C₀).comp (chart.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ P)))))
    (hhost : AmbientOrdinaryJetHost r j C₀ chart σ sign p₀) :
    MovingOrdinaryQuadraticFloor r j C₀ chart σ sign p₀ := by
  obtain ⟨d,ψ,z,rad,menu,n,c,h,_⟩ := exists_covering_moving_ordinary_quadratic_floor
    r j C₀ hC chart σ sign p₀ hn hhost
  exact ⟨d,ψ,z,rad,menu,n,c,h⟩

variable {K ι κ : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The same marked ordinary point carries the spectral derivative and
Gaussian, and is the center of the moving all-quadratics host. -/
theorem exists_ambient_spectral_direction_with_moving_quadratic_floor {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (C : S →L[ℝ] N)
    (dC : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j C (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,0)))).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice))))
    (b₁ b₂ : (mixedStressRieszPencil j C (chart (1,0))).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C (chart (1,0))).rangeᗮ)
    (hgood :
      let u := chart (1,0)
      let red := (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C dC e u b₁ row
      let B := materialShapeTables j metric C dC e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h)) : 
    ∃ path : ℝ → K, ∃ t₀ : ℝ,
      AmbientSpectralDirectionOn r j metric C dC e chart slice σ sign path t₀ ∧
      MovingOrdinaryQuadraticFloor r j C chart σ sign (slice (path t₀)) := by
  obtain ⟨p,t,phase,hn'⟩ := exists_transverse_ambient_spectral_direction_of_rank_and_readings hr j metric hm e
    C dC hC hdim chart slice σ sign hsign hcor hn b₁ b₂ target hgood
  refine ⟨p,t,phase,?_⟩
  obtain ⟨b,Q,g₀,g,H,q,c,h,_⟩ := phase
  exact exists_moving_ordinary_quadratic_floor r j C hC chart σ sign (slice (p t)) hn' h.1

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.eventually_same_homogeneous_angular_menu
#print axioms CriticalEmbedding.SignedPencils.P04.exists_moving_ordinary_quadratic_floor

#print axioms CriticalEmbedding.SignedPencils.P04.exists_ambient_spectral_direction_with_moving_quadratic_floor
