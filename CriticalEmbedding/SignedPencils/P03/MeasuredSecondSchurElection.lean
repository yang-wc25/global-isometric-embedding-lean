import CriticalEmbedding.SignedPencils.P03.MovingSchurGraphPullback

/-! # The two measured readings in the moving angular incidence

The held forms and tested plane depend on both the slow mark and the
measured second reading. The projected frame, second reading, directions
and slow mark all come from the same point of the angular incidence. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff MeasureTheory

variable {K H Z V S X Y : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p d G r J : ℕ} (j : (K × H) ≃L[ℝ] Z)
  (M : S × V → MaterialCubicOperator Z X) (τ : S × V → Y →L[ℝ] X)
  (O : Set (S × V)) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O) (hτ : ContDiffOn ℝ ∞ τ O)
  (hZ : finrank ℝ Z = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (F : RealChartSpace p × S → (K →L[ℝ] H) × V) (hF : ContDiffOn ℝ ∞ F D)
  (hr : ∀ x ∈ D, Function.Surjective (fderiv ℝ (fun q => F (q,x.2)) x.1))

include hO hM hτ hZ hn hD hF hr in
theorem ae_secondReading_angular_failure_tuples
    (hcost : finrank ℝ S+G*finrank ℝ X < G*d+G*(finrank ℝ Y-(J+G*r+1))) :
    ∀ᵐ q : RealChartSpace p, ∀ (A : Set (Fin G → RealChartSpace d))
      (φ : (Fin G → RealChartSpace d) → Fin G → CubicKernelCoordinates X) (z : Fin G → RealChartSpace d),
      IsOpen A → z ∈ A → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ w ∈ A, ∀ s, (q,s) ∈ D → (s,(F (q,s)).2) ∈ O →
        ¬ movingSchurFailureTuple M τ r J (s,(F (q,s)).2) (originalGraphFrame j (F (q,s)).1)
          (fun i => (cubicKernelCoordinatesEquiv X).symm (φ w i)) := by
  classical
  obtain ⟨I,hI,m,U,g,hg,hcover⟩ :=
    movingSchurFailure_global (K := K) (G := G) (r := r) (J := J) M τ O hO hM hτ hZ hn
  letI : Countable I := hI
  let mark := fun i u => (g i u).1.1
  let reading := fun i u => ((g i u).2.1,(g i u).1.2)
  let direction := fun i u => (g i u).2.2
  let bad := fun (s : S × V) (f : K →ₗ[ℝ] Z) (x : Fin G → CubicKernelCoordinates X) =>
    s ∈ O ∧ movingSchurFailureTuple M τ r J s f (fun i => (cubicKernelCoordinatesEquiv X).symm (x i))
  have gauge (s) (f) (x) (e : K ≃L[ℝ] K) (h : bad s f x) : bad s (f.comp e.toLinearMap) x := by
    obtain ⟨hs,hM',hτ',hsy,hD',hbad⟩ := h
    refine ⟨hs,hM',hτ',hsy,hD',?_⟩
    exact orderedSchurFailureTuple_reindex _ _ _ _ e.symm.toLinearEquiv hbad
  have hcov (s) (f) (x) (h : bad s f x) : ∃ i u, u ∈ U i ∧ mark i u=s.1 ∧
      reading i u=(cubicKernelCoordinatesEquiv _ f,s.2) ∧ direction i u=x := by
    let v : MovingSchurTupleSpace (S × V) K Z X G := (s,cubicKernelCoordinatesEquiv _ f,x)
    have hv : v ∈ ⋃ i, g i '' U i := by
      apply hcover
      change s ∈ O ∧ movingSchurFailureTuple M τ r J s
        ((cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _ f))
        (fun i => (cubicKernelCoordinatesEquiv X).symm (x i))
      rw [LinearEquiv.symm_apply_apply]
      exact h
    obtain ⟨i,u,hu,he⟩ := mem_iUnion.mp hv
    exact ⟨i,u,hu,congrArg (fun w : MovingSchurTupleSpace (S × V) K Z X G => w.1.1) he,
      congrArg (fun w : MovingSchurTupleSpace (S × V) K Z X G => (w.2.1,w.1.2)) he,
      congrArg (fun w : MovingSchurTupleSpace (S × V) K Z X G => w.2.2) he⟩
  have hc (i : I) : m i < finrank ℝ (K →ₗ[ℝ] Z)+finrank ℝ V+G*d := by
    have h := (hg i).2.2
    rw [Module.finrank_prod] at h
    omega
  filter_upwards [ae_graph_frame_second_matching j D hD F hF hr bad gauge m U mark reading direction
    hc (fun i => (hg i).1) (fun i => (hg i).2.1.fst.fst)
    (fun i => (hg i).2.1.snd.fst.prodMk (hg i).2.1.fst.snd) (fun i => (hg i).2.1.snd.snd) hcov] with q hq
  intro A φ z hA hz hφ hi
  obtain ⟨w,hw,hm⟩ := hq A φ z hA hz hφ hi
  exact ⟨w,hw,fun s hs hO' hfail => hm s hs ⟨hO',hfail⟩⟩

end CriticalEmbedding.SignedPencils.P03
