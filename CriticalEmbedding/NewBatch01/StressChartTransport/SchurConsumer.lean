import CriticalEmbedding.NewBatch01.StressChartTransport.Fixed
import CriticalEmbedding.NewBatch01.MovingSchur.Transport

noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1 Set Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch01

set_option maxHeartbeats 800000 in
set_option maxSynthPendingDepth 4 in
example :
    ∀ {D S V Y P : Type*}
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      [NormedAddCommGroup P] [NormedSpace ℝ P]
      (j : D → S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y)
      (p₀ : D) {O : Set D} (_hO : IsOpen O) (_hp₀ : p₀ ∈ O)
      (_hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀)),
    letI : FiniteDimensional ℝ Y := FiniteDimensional.of_surjective (B p₀).toLinearMap honto
    let E := fun p : D => ((j p).trans (j p₀).symm).toContinuousLinearEquiv
    let J := fun p : D => (E p).toContinuousLinearMap
    let Bfix := fun p : D => (B p).comp (E p).symm.toContinuousLinearMap
    let K := (Bfix p₀).ker
    ContDiffOn ℝ ∞ J O →
      Bfix p₀ = B p₀ ∧
      ∃ (c : KernelAtlasChart Bfix K p₀)
        (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] K),
        c.domain ⊆ O ∧ c.inclusion p₀ = K.subtypeL ∧
        c.coordinates = K.orthogonalProjectionOnto ∧ ContDiffOn ℝ ∞ L c.domain ∧
        L p₀ = mixedStressRieszPencil (j p₀) (Bfix p₀) ∧
        (∀ p ∈ c.domain, ∀ ξ : StrongDual ℝ V,
          L p ξ = (InnerProductSpace.toDual ℝ K).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (coordinatePencilOperator (j p₀) ξ (c.inclusion p)) ∧
          (L p ξ).ker = (normedMixedStressPencil (j p) (B p) ξ).ker) ∧
        ∀ (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (θ₀ : P),
          let ξ₀ := e (1, θ₀)
          let M := fun w : D × P => L w.1 (e (1, w.2))
          let M₀ := M (p₀, θ₀)
          let Ω : Set (D × P) := (c.domain ×ˢ (Set.univ : Set P)) ∩
            M ⁻¹' {C | (rankQBlockA M₀ C).IsInvertible}
          let R := fun w : D × P => rankQSchur M₀ (M w)
          IsOpen Ω ∧ (p₀, θ₀) ∈ Ω ∧ ContDiffOn ℝ ∞ R Ω ∧
            (∀ (δp : D) (δθ : P), fderiv ℝ R (p₀, θ₀) (δp, δθ) =
              rankQNormalBlock M₀ (((fderiv ℝ L p₀) δp) ξ₀ + L p₀ (e (0, δθ)))) ∧
            ∀ (δp : D) (b : StrongDual ℝ V),
              b ∈ (normedMixedStressPencil (j p₀) (B p₀) ξ₀).ker →
              ∀ u : K, -(inner ℝ ((((fderiv ℝ L p₀) δp) ξ₀) b) u) =
                metricRowCoefficient (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
                  (B p₀) (mixedStressCovector (j p₀) ξ₀ b)
                  (((fderiv ℝ B p₀) δp) (u : S) - B p₀ (((fderiv ℝ J p₀) δp) (u : S)))
  := by
  intro D S V Y P _ _ _ _ _ _ _ _ _ _ _ _ j B p₀ O hO hp₀ hB honto
  let : FiniteDimensional ℝ Y := FiniteDimensional.of_surjective (B p₀).toLinearMap honto
  let E := fun p : D => ((j p).trans (j p₀).symm).toContinuousLinearEquiv
  let J := fun p : D => (E p).toContinuousLinearMap
  let Bfix := fun p : D => (B p).comp (E p).symm.toContinuousLinearMap
  let K := (Bfix p₀).ker
  refine fun (hJ : ContDiffOn ℝ ∞ J O) => ?_
  obtain ⟨hbase, hfix, _, hker, hder⟩ :=
    fixed_row_data_of_moving_stress_chart j B p₀ hO hp₀ hB hJ
  have hcenter : Bfix p₀ = B p₀ := hbase
  have hfixOnto : Function.Surjective (Bfix p₀) := by
    rw [hcenter]
    exact honto
  obtain ⟨c, L, hcO, hinc, hcoords, hL, hL₀, hframe, hschur⟩ :=
    exists_central_kernel_mixedStress_joint_schur_data (P := P)
      (j p₀) Bfix p₀ hO hp₀ hfix hfixOnto
  refine ⟨hcenter, c, L, hcO, hinc, hcoords, hL, hL₀, ?_, ?_⟩
  · intro p hp ξ
    refine ⟨(hframe p hp ξ).1, ?_⟩
    have hf := (hframe p hp ξ).2
    change (L p ξ).ker = (normedMixedStressPencil (j p₀) (Bfix p) ξ).ker at hf
    exact hf.trans (hker p ξ)
  · intro e θ₀
    let ξ₀ := e (1, θ₀)
    obtain ⟨hΩ, hxΩ, hR, hdR⟩ := hschur e θ₀
    refine ⟨hΩ, hxΩ, hR, hdR, ?_⟩
    intro δp b hb u
    let T := coordinatePencilOperator (F := K) (j p₀) ξ₀
    let N := fun p : D => T (c.inclusion p)
    have hbN : b ∈ (N p₀).ker := by
      change b ∈ (coordinatePencilOperator (j p₀) ξ₀ (c.inclusion p₀)).ker
      rw [c.coordinatePencil_ker (j p₀) ξ₀ p₀ c.center_mem, hker p₀ ξ₀]
      exact hb
    have hn := c.isOpen_domain.mem_nhds c.center_mem
    have hdL : DifferentiableAt ℝ L p₀ :=
      (hL.contDiffAt hn).differentiableAt (by simp)
    have hdI : DifferentiableAt ℝ c.inclusion p₀ :=
      (c.smooth_inclusion.contDiffAt hn).differentiableAt (by simp)
    have hdT : HasFDerivAt (fun I : K →L[ℝ] S => T I) T (c.inclusion p₀) :=
      T.hasFDerivAt
    have hdN : DifferentiableAt ℝ N p₀ := (hdT.comp p₀ hdI.hasFDerivAt).differentiableAt
    let F : (StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] K) →L[ℝ] ℝ :=
      (((InnerProductSpace.toDual ℝ K) u).comp (ContinuousLinearMap.apply ℝ K b)).comp
        (ContinuousLinearMap.apply ℝ (StrongDual ℝ V →L[ℝ] K) ξ₀)
    let G : (StrongDual ℝ V →L[ℝ] StrongDual ℝ K) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (StrongDual ℝ K) b)
    have hsame : (fun p : D => F (L p)) =ᶠ[𝓝 p₀] fun p => G (N p) := by
      filter_upwards [hn] with p hp
      change inner ℝ u (L p ξ₀ b) = N p b u
      calc
        inner ℝ u (L p ξ₀ b) = inner ℝ (L p ξ₀ b) u := real_inner_comm _ _
        _ = N p b u := by
          rw [(hframe p hp ξ₀).1]
          change inner ℝ ((InnerProductSpace.toDual ℝ K).symm (N p b)) u = N p b u
          exact InnerProductSpace.toDual_symm_apply
    have dF : HasFDerivAt (fun p : D => F (L p)) (F.comp (fderiv ℝ L p₀)) p₀ :=
      F.hasFDerivAt.comp p₀ hdL.hasFDerivAt
    have dG : HasFDerivAt (fun p : D => G (N p)) (G.comp (fderiv ℝ N p₀)) p₀ :=
      G.hasFDerivAt.comp p₀ hdN.hasFDerivAt
    have hfg : fderiv ℝ (fun p : D => F (L p)) p₀ = fderiv ℝ (fun p : D => G (N p)) p₀ :=
      hsame.fderiv_eq
    rw [dF.fderiv, dG.fderiv] at hfg
    have hpair : inner ℝ u ((((fderiv ℝ L p₀) δp) ξ₀) b) = ((fderiv ℝ N p₀) δp) b u :=
      congrArg (fun d : D →L[ℝ] ℝ => d δp) hfg
    let H := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    let read := mixedStressCovector (j p₀) ξ₀ b
    have hH (q : S) (hq : q ≠ 0) : 0 < H q q := real_inner_self_pos.mpr hq
    have hdB : DifferentiableAt ℝ Bfix p₀ :=
      (hfix.contDiffAt (hO.mem_nhds hp₀)).differentiableAt (by simp)
    have hreading := c.coordinatePencil_derivative_reading (j p₀) ξ₀ b p₀ c.center_mem
      hdB hfixOnto H hH hbN δp u
    have hu : c.inclusion p₀ u = (u : S) :=
      congrArg (fun I : K →L[ℝ] S => I u) hinc
    have hcoeff : metricRowCoefficient H (Bfix p₀) read = metricRowCoefficient H (B p₀) read :=
      congrArg (fun C : S →L[ℝ] Y => metricRowCoefficient H C read) hcenter
    have hdrow : ((fderiv ℝ Bfix p₀) δp) (c.inclusion p₀ u) =
        ((fderiv ℝ B p₀) δp) (u : S) - B p₀ (((fderiv ℝ J p₀) δp) (u : S)) :=
      (congrArg (fun q : S => ((fderiv ℝ Bfix p₀) δp) q) hu).trans (hder δp (u : S))
    calc
      -(inner ℝ ((((fderiv ℝ L p₀) δp) ξ₀) b) u) =
          -(((fderiv ℝ N p₀) δp) b u) := congrArg Neg.neg ((real_inner_comm _ _).trans hpair)
      _ = metricRowCoefficient H (Bfix p₀) read (((fderiv ℝ Bfix p₀) δp) (c.inclusion p₀ u)) :=
        hreading
      _ = _ := by rw [hcoeff, hdrow]

end CriticalEmbedding.NewBatch01
