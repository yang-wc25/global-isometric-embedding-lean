/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Instances.Real

import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Submersions from surjective manifold derivatives

This file proves that a map from a Banach manifold to a finite-dimensional manifold over `ℝ` or
`ℂ` is a submersion at a point when it is smooth on a neighbourhood and its manifold derivative
there is surjective, and derives the finite-dimensional criterion.
-/

/-
Adapted from facebookresearch/atlas-lean at commit 5cf485caafa7e15346bbd096a9e81dccd67aeee9.
Upstream file: MathlibExt/Geometry/Manifold/SubmersionOfSurjectiveMFDeriv.lean.
The options below preserve the upstream lakefile settings for implicit binders.
See the accompanying LICENSE.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open scoped Topology ContDiff
open Manifold

noncomputable section

private theorem submersionSurj_split
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (A : E →L[𝕜] F) (hA : Function.Surjective A) :
    ∃ e : E ≃L[𝕜] F × LinearMap.ker (A : E →ₗ[𝕜] F), ∀ z, (e z).1 = A z := by
  obtain ⟨Rlin, hRlin⟩ := LinearMap.exists_rightInverse_of_surjective
    (f := (A : E →ₗ[𝕜] F)) (LinearMap.range_eq_top.mpr hA)
  let R : F →L[𝕜] E := Rlin.toContinuousLinearMap
  have hR : Function.RightInverse R A := by
    intro y
    have h := congrArg (fun g : F →ₗ[𝕜] F ↦ g y) hRlin
    simpa [R] using h
  let e := ContinuousLinearEquiv.equivOfRightInverse A R hR
  exact ⟨e, fun z ↦ ContinuousLinearEquiv.fst_equivOfRightInverse A R hR z⟩

private theorem submersionSurj_eventually_contDiffAt_writtenInExtChartAt
    {𝕜 E E'' H G M N : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} [I.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) :
    ∀ᶠ z in 𝓝 (extChartAt I x x),
      ContDiffAt 𝕜 n (writtenInExtChartAt I J x f) z := by
  have hfx : ContMDiffAt I J n f x := hfn.self_of_nhds
  have hxSource : (chartAt H x).source ∈ 𝓝 x :=
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)
  have hfxSource : f ⁻¹' (chartAt G (f x)).source ∈ 𝓝 x :=
    hfx.continuousAt <| (chartAt G (f x)).open_source.mem_nhds (mem_chart_source G (f x))
  have hyGood : ∀ᶠ y in 𝓝 x,
      ContMDiffAt I J n f y ∧ y ∈ (chartAt H x).source ∧
        f y ∈ (chartAt G (f x)).source := by
    filter_upwards [hfn, hxSource, hfxSource] with y hfy hySource hfySource
    exact ⟨hfy, hySource, hfySource⟩
  have hyGood' : ∀ᶠ y in 𝓝 ((extChartAt I x).symm (extChartAt I x x)),
      ContMDiffAt I J n f y ∧ y ∈ (chartAt H x).source ∧
        f y ∈ (chartAt G (f x)).source := by
    simpa only [extChartAt_to_inv] using hyGood
  have hzGood := (continuousAt_extChartAt_symm x) hyGood'
  filter_upwards [extChartAt_target_mem_nhds x, hzGood] with z hz hgood
  rcases hgood with ⟨hfz, hzSource, hfzSource⟩
  have hcharts := ((contMDiffAt_iff_of_mem_source hzSource hfzSource).mp hfz).2
  rw [(extChartAt I x).right_inv hz] at hcharts
  rw [I.range_eq_univ, contDiffWithinAt_univ] at hcharts
  simpa [writtenInExtChartAt] using hcharts

private theorem submersionSurj_eventually_isInvertible_fderiv
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {f : E → F} {a : E} (hn : n ≠ 0)
    (hf : ContDiffAt 𝕜 n f a) (f' : E ≃L[𝕜] F)
    (hf' : HasFDerivAt f (f' : E →L[𝕜] F) a) :
    ∀ᶠ z in 𝓝 a, (fderiv 𝕜 f z).IsInvertible := by
  have ha : (fderiv 𝕜 f a).IsInvertible := by
    rw [hf'.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  exact hf.continuousAt_fderiv hn ha.eventually_nhds

private theorem submersionSurj_partialDiffeomorph_of_hasFDerivAt_equiv
    {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {f : E → F} {a : E}
    (hfn : ∀ᶠ z in 𝓝 a, ContDiffAt 𝕜 n f z) (f' : E ≃L[𝕜] F)
    (hf' : HasFDerivAt f (f' : E →L[𝕜] F) a) (hn : n ≠ 0) :
    ∃ Φ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, F) E F n,
      a ∈ Φ.source ∧ Set.EqOn f Φ Φ.source := by
  have hf : ContDiffAt 𝕜 n f a := hfn.self_of_nhds
  let e₀ := hf.toOpenPartialHomeomorph f hf' hn
  have he₀ : (e₀ : E → F) = f := hf.toOpenPartialHomeomorph_coe hf' hn
  have ha : a ∈ e₀.source := hf.mem_toOpenPartialHomeomorph_source hf' hn
  have hInv := submersionSurj_eventually_isInvertible_fderiv hn hf f' hf'
  have hgood : ∀ᶠ z in 𝓝 a,
      ContDiffAt 𝕜 n f z ∧ (fderiv 𝕜 f z).IsInvertible := hfn.and hInv
  obtain ⟨U, hU, hUopen, haU⟩ := eventually_nhds_iff.mp hgood
  let e := e₀.restrOpen U hUopen
  have hae : a ∈ e.source := by
    simpa only [e, OpenPartialHomeomorph.restrOpen_source] using ⟨ha, haU⟩
  have he_contDiff : ContDiffOn 𝕜 n e e.source := by
    intro z hz
    have hzU : z ∈ U := by
      simpa only [e, OpenPartialHomeomorph.restrOpen_source] using hz.2
    rw [OpenPartialHomeomorph.coe_restrOpen, he₀]
    exact (hU z hzU).1.contDiffWithinAt
  have he_symm_contDiff : ContDiffOn 𝕜 n e.symm e.target := by
    intro y hy
    have hzs : e.symm y ∈ e.source := e.map_target hy
    have hzU : e.symm y ∈ U := by
      simpa only [e, OpenPartialHomeomorph.restrOpen_source] using hzs.2
    obtain ⟨e', he'⟩ := (hU (e.symm y) hzU).2
    have hderiv : HasFDerivAt f (e' : E →L[𝕜] F) (e.symm y) := by
      rw [he']
      exact ((hU (e.symm y) hzU).1.differentiableAt hn).hasFDerivAt
    have hderiv_e : HasFDerivAt e (e' : E →L[𝕜] F) (e.symm y) := by
      rw [OpenPartialHomeomorph.coe_restrOpen, he₀]
      exact hderiv
    have he_at : ContDiffAt 𝕜 n e (e.symm y) := by
      rw [OpenPartialHomeomorph.coe_restrOpen, he₀]
      exact (hU (e.symm y) hzU).1
    exact (e.contDiffAt_symm hy hderiv_e he_at).contDiffWithinAt
  let Φ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, F) E F n := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he_contDiff.contMDiffOn
    contMDiffOn_invFun := he_symm_contDiff.contMDiffOn
  }
  refine ⟨Φ, hae, ?_⟩
  intro z hz
  change f z = e z
  rw [OpenPartialHomeomorph.coe_restrOpen, he₀]

private theorem submersionSurj_localNormalForm
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {n : ℕ∞ω} {g : E → F} {a : E} (hn : n ≠ 0)
    (hgn : ∀ᶠ z in 𝓝 a, ContDiffAt 𝕜 n g z)
    (A : E →L[𝕜] F) (hg' : HasFDerivAt g A a) (hA : Function.Surjective A) :
    ∃ (e : E ≃L[𝕜] F × LinearMap.ker (A : E →ₗ[𝕜] F))
      (Φ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) E E n),
      a ∈ Φ.source ∧ Set.EqOn (g ∘ Φ.symm) (Prod.fst ∘ e) Φ.target := by
  obtain ⟨e, he⟩ := submersionSurj_split A hA
  let B : E →L[𝕜] LinearMap.ker (A : E →ₗ[𝕜] F) :=
    (ContinuousLinearMap.snd 𝕜 F _).comp e.toContinuousLinearMap
  let q : E → E := fun z ↦ e.symm (g z, B z)
  have hB : HasFDerivAt (fun z ↦ B z) B a := B.hasFDerivAt
  have hq' : HasFDerivAt q (ContinuousLinearMap.id 𝕜 E) a := by
    have hcomp := e.symm.hasFDerivAt.comp a (hg'.prodMk hB)
    have hlin : e.symm.toContinuousLinearMap.comp (A.prod B) =
        ContinuousLinearMap.id 𝕜 E := by
      ext z
      change e.symm (A z, B z) = z
      apply e.injective
      rw [e.apply_symm_apply]
      ext
      · simpa using (he z).symm
      · simp [B]
    change HasFDerivAt (e.symm ∘ fun z ↦ (g z, B z)) (ContinuousLinearMap.id 𝕜 E) a
    simpa only [hlin] using hcomp
  have hqn : ∀ᶠ z in 𝓝 a, ContDiffAt 𝕜 n q z := by
    filter_upwards [hgn] with z hgz
    dsimp only [q]
    fun_prop
  obtain ⟨Φ, haΦ, hqΦ⟩ :=
    submersionSurj_partialDiffeomorph_of_hasFDerivAt_equiv
      hqn (ContinuousLinearEquiv.refl 𝕜 E) hq' hn
  refine ⟨e, Φ, haΦ, ?_⟩
  intro z hz
  have hzs : Φ.symm z ∈ Φ.source := Φ.map_target hz
  have hqeq := hqΦ hzs
  have hright := Φ.right_inv hz
  change g (Φ.symm z) = (e z).1
  calc
    g (Φ.symm z) = (e (q (Φ.symm z))).1 := by simp [q]
    _ = (e (Φ (Φ.symm z))).1 := congrArg (fun w ↦ (e w).1) hqeq
    _ = (e z).1 := congrArg (fun w ↦ (e w).1) hright

private def submersionSurj_modelPartialDiffeomorph
    {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] (n : ℕ∞ω) :
    PartialDiffeomorph I 𝓘(𝕜, E) H E n where
  toPartialEquiv := I.toHomeomorph.toPartialEquiv
  open_source := by simp
  open_target := by simp
  contMDiffOn_toFun := I.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    simpa [ModelWithCorners.toHomeomorph, I.range_eq_univ] using
      (I.contMDiffOn_symm (n := n))

private theorem submersionSurj_mk_of_localNormalForm
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E E'' K H G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} [I.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hf : ContinuousAt f x)
    (e : E ≃L[𝕜] E'' × K)
    (Φ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) E E n)
    (hxΦ : extChartAt I x x ∈ Φ.source)
    (hnormal : Set.EqOn (writtenInExtChartAt I J x f ∘ Φ.symm)
      (Prod.fst ∘ e) Φ.target) :
    IsSubmersionAt I J n f x := by
  let IΦ : PartialDiffeomorph I I H H n :=
    (submersionSurj_modelPartialDiffeomorph I n).trans
      (Φ.trans (submersionSurj_modelPartialDiffeomorph I n).symm)
  let domChart : OpenPartialHomeomorph M H :=
    (chartAt H x).trans IΦ.toOpenPartialHomeomorph
  have hIΦcoe : (IΦ.toOpenPartialHomeomorph : H → H) = IΦ := by
    funext y
    rfl
  have hIΦsymmcoe : (IΦ.toOpenPartialHomeomorph.symm : H → H) = IΦ.symm := by
    funext y
    rfl
  have hxdom : x ∈ domChart.source := by
    simpa only [domChart, IΦ, submersionSurj_modelPartialDiffeomorph,
      OpenPartialHomeomorph.trans_toPartialEquiv,
      PartialDiffeomorph.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv,
      PartialDiffeomorph.trans_toPartialEquiv, PartialDiffeomorph.symm_toPartialEquiv,
      PartialEquiv.trans_source, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, Equiv.toPartialEquiv_source,
      Equiv.toPartialEquiv_apply, Homeomorph.coe_toEquiv, PartialEquiv.symm_source,
      Equiv.toPartialEquiv_target, Set.preimage_univ, Set.inter_univ, Set.univ_inter,
      Set.mem_inter_iff, mem_chart_source, Set.mem_preimage,
      ModelWithCorners.toHomeomorph_apply, true_and, extChartAt,
      OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
      ModelWithCorners.toPartialEquiv_coe, Function.comp_apply] using hxΦ
  have hdom : domChart ∈ IsManifold.maximalAtlas I n M := by
    apply domChart.mem_maximalAtlas_of_contMDiffOn
    · simpa [domChart, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.coe_trans,
        PartialDiffeomorph.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv,
        hIΦcoe] using
        IΦ.contMDiffOn.comp
          (contMDiffOn_chart.mono Set.inter_subset_left) Set.inter_subset_right
    · simpa [domChart, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.coe_trans_symm,
        PartialDiffeomorph.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv,
        hIΦsymmcoe] using
        (contMDiffOn_chart_symm (I := I) (x := x)).comp
          (IΦ.symm.contMDiffOn.mono Set.inter_subset_left) Set.inter_subset_right
  apply IsSubmersionAt.mk_of_continuousAt hf e domChart (chartAt G (f x))
  · exact hxdom
  · exact mem_chart_source G (f x)
  · exact hdom
  · exact IsManifold.chart_mem_maximalAtlas (f x)
  · intro z hz
    simp only [OpenPartialHomeomorph.extend, submersionSurj_modelPartialDiffeomorph,
      OpenPartialHomeomorph.trans_toPartialEquiv,
      PartialDiffeomorph.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv,
      PartialDiffeomorph.trans_toPartialEquiv, PartialDiffeomorph.symm_toPartialEquiv,
      PartialEquiv.trans_target, ModelWithCorners.target_eq,
      ModelWithCorners.toPartialEquiv_coe_symm, PartialEquiv.symm_target,
      Equiv.toPartialEquiv_source, PartialEquiv.symm_symm, Equiv.toPartialEquiv_apply,
      Homeomorph.coe_toEquiv, Set.univ_inter, PartialEquiv.coe_trans_symm,
      Equiv.toPartialEquiv_target, Set.preimage_univ, Set.inter_univ,
      Equiv.toPartialEquiv_symm_apply, Homeomorph.coe_symm_toEquiv, Set.preimage_inter,
      Set.mem_inter_iff, Set.mem_range, Set.mem_preimage, ModelWithCorners.toHomeomorph_apply,
      Function.comp_apply, ModelWithCorners.toHomeomorph_symm_apply, PartialEquiv.coe_trans,
      ModelWithCorners.toPartialEquiv_coe, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph,
      PartialHomeomorph.coe_toPartialEquiv_symm,
      OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, domChart, IΦ] at hz ⊢
    have hIz : I (I.symm z) = z := I.toHomeomorph.apply_symm_apply z
    rw [hIz] at hz ⊢
    simpa [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      Function.comp_apply] using hnormal hz.2.1

namespace Manifold.IsSubmersionAt

universe u

/-- A map from a Banach manifold to a finite-dimensional manifold over `ℝ` or `ℂ` is a
submersion at a point if it is `C^n` on a neighbourhood and its manifold derivative there is
surjective. -/
theorem of_surjective_mfderiv
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type u} {E'' H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} [I.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hn : 1 ≤ n)
    (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hderiv : Function.Surjective (mfderiv I J f x)) :
    IsSubmersionAt I J n f x := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  let g : E → E'' := writtenInExtChartAt I J x f
  let a : E := extChartAt I x x
  let A : E →L[𝕜] E'' :=
    (tangentSpaceCastModel J (f x)) ∘L mfderiv I J f x ∘L
      (tangentSpaceCastModel I x).symm
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have hfx : ContMDiffAt I J n f x := hfn.self_of_nhds
  have hgn : ∀ᶠ z in 𝓝 a, ContDiffAt 𝕜 n g z := by
    simpa [g, a] using submersionSurj_eventually_contDiffAt_writtenInExtChartAt hfn
  have hmd : MDifferentiableAt I J f x := hfx.mdifferentiableAt hn0
  have hg' : HasFDerivAt g A a := by
    have hcharts := hmd.hasMFDerivAt.2
    simpa [g, a, A, I.range_eq_univ] using hcharts
  have hA : Function.Surjective A := by
    intro y
    obtain ⟨v, hv⟩ := hderiv ((tangentSpaceCastModel J (f x)).symm y)
    refine ⟨tangentSpaceCastModel I x v, ?_⟩
    simp [A, hv]
  obtain ⟨e, Φ, haΦ, hnormal⟩ :=
    submersionSurj_localNormalForm hn0 hgn A hg' hA
  exact submersionSurj_mk_of_localNormalForm hfx.continuousAt e Φ haΦ hnormal

end Manifold.IsSubmersionAt

namespace MathlibExt.Geometry.Manifold.SubmersionOfSurjectiveMFDerivWanted

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type u} {E'' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
variable {n : ℕ∞ω}

/--
A map between finite-dimensional manifolds without boundary over `ℝ` or `ℂ` that is `C^n` on a
neighbourhood of `x` and has surjective differential at `x` is a submersion at `x`.
Sources: Mathlib `Mathlib/Geometry/Manifold/Submersion.lean` TODO (finite-dimensional
surjective-`mfderiv` criterion); J. Lee, Introduction to Smooth Manifolds, 2nd ed., Ch. 4.

Proves `Wanted` entry `submersionAt_of_surjective_mfderiv`.

Proof: Split the surjective derivative, augment the map by its kernel coordinate, and apply the
inverse function theorem to obtain charts in which the map is the first projection.
-/
theorem submersionAt_of_surjective_mfderiv
    [CompleteSpace 𝕜] [IsRCLikeNormedField 𝕜]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E'']
    [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M}
    (hn : 1 ≤ n) (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hderiv : Function.Surjective (mfderiv I J f x)) :
    IsSubmersionAt I J n f x := by
  let _ : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  exact Manifold.IsSubmersionAt.of_surjective_mfderiv hn hfn hderiv

end MathlibExt.Geometry.Manifold.SubmersionOfSurjectiveMFDerivWanted

namespace CriticalEmbedding.NewBatch10

open Set Filter

/-- Restrict a split coordinate system to one level of its first coordinate. -/
private theorem exists_slice_fiber_chart {W F K : Type*}
    [TopologicalSpace W] [TopologicalSpace F] [TopologicalSpace K]
    (α : OpenPartialHomeomorph W (F × K)) (d : F) (Z : Set W)
    (hm : ∀ w ∈ α.source, w ∈ Z ↔ (α w).1 = d)
    (z : Z) (hz : z.1 ∈ α.source) :
    ∃ e : OpenPartialHomeomorph Z K,
      e.source = (Subtype.val : Z → W) ⁻¹' α.source ∧
      e.target = (fun k : K ↦ (d, k)) ⁻¹' α.target ∧
      (∀ w : Z, e w = (α w.1).2) ∧
      (∀ k ∈ e.target, (e.symm k).1 = α.symm (d, k)) ∧ z ∈ e.source := by
  classical
  let U : Set Z := (Subtype.val : Z → W) ⁻¹' α.source
  let V : Set K := (fun k : K ↦ (d, k)) ⁻¹' α.target
  let q (w : Z) : K := (α w.1).2
  have hpair (w : Z) (hw : w ∈ U) : (d, q w) = α w.1 :=
    Prod.ext ((hm w.1 hw).mp w.2).symm rfl
  have hq (w : Z) (hw : w ∈ U) : q w ∈ V := by
    change (d, q w) ∈ α.target
    rw [hpair w hw]
    exact α.map_source hw
  have hin (k : K) (hk : k ∈ V) : α.symm (d, k) ∈ Z := by
    apply (hm _ (α.map_target hk)).mpr
    rw [α.right_inv hk]
  let vback (k : ↥V) : Z := ⟨α.symm (d, k.1), hin k.1 k.2⟩
  let g (k : K) : Z := if h : k ∈ V then vback ⟨k, h⟩ else z
  have hval (k : K) (hk : k ∈ V) : (g k).1 = α.symm (d, k) := by
    simp only [g, dif_pos hk, vback]
  have hv : Continuous vback :=
    (α.continuousOn_symm.comp_continuous (f := fun k : ↥V ↦ (d, k.1))
      (continuous_const.prodMk continuous_subtype_val) (fun k ↦ k.2)).subtype_mk _
  have hg : ContinuousOn g V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : V.domRestrict g = vback := by
      funext k
      change (if h : k.1 ∈ V then vback ⟨k.1, h⟩ else z) = vback k
      rw [dif_pos k.2]
    rw [he]
    exact hv
  let e : OpenPartialHomeomorph Z K := {
    toFun := q
    invFun := g
    source := U
    target := V
    map_source' := fun {w} hw ↦ hq w hw
    map_target' := by
      intro k hk
      change (g k).1 ∈ α.source
      rw [hval k hk]
      exact α.map_target hk
    left_inv' := by
      intro w hw
      apply Subtype.ext
      change (g (q w)).1 = w.1
      rw [hval (q w) (hq w hw), hpair w hw, α.left_inv hw]
    right_inv' := by
      intro k hk
      change (α (g k).1).2 = k
      rw [hval k hk, α.right_inv hk]
    open_source := α.open_source.preimage continuous_subtype_val
    open_target := α.open_target.preimage (continuous_const.prodMk continuous_id)
    continuousOn_toFun :=
      (α.continuousOn.comp (continuous_subtype_val.continuousOn :
        ContinuousOn (Subtype.val : Z → W) U) (fun {_} hw ↦ hw)).snd
    continuousOn_invFun := hg }
  exact ⟨e, rfl, rfl, fun _ ↦ rfl, hval, hz⟩

/-- Ambient formulas for a chart and for the inclusion composed with its inverse. -/
private structure RegularSliceChart {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W]
    (I : ModelWithCorners ℝ E H) (Z : Set W) (K : Type*) [NormedAddCommGroup K]
    [NormedSpace ℝ K] (z : Z) where
  chart : OpenPartialHomeomorph Z K
  mem_source : z ∈ chart.source
  forward : W → K
  backward : K → W
  forward_eq : ∀ w : Z, chart w = forward w.1
  backward_eq : ∀ k ∈ chart.target, (chart.symm k).1 = backward k
  smooth_forward : ∀ w : Z, w ∈ chart.source → ContMDiffAt I 𝓘(ℝ, K) ∞ forward w.1
  smooth_backward : ∀ k ∈ chart.target, ContMDiffAt 𝓘(ℝ, K) I ∞ backward k

private theorem nonempty_regularSliceChart
    {E F K H W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
    (Z : Set W) (z : Z)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ K)
    (U : Set W) (φ : W → F) (hU : IsOpen U) (hz : z.1 ∈ U)
    (hφ : ContMDiffOn I 𝓘(ℝ,F) ∞ φ U)
    (honto : Function.Surjective (mvfderiv I φ z.1))
    (hZ : ∀ w ∈ U, w ∈ Z ↔ φ w = 0) : Nonempty (RegularSliceChart I Z K z) := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hnear : ∀ᶠ w in 𝓝 z.1, ContMDiffAt I 𝓘(ℝ,F) ∞ φ w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hφ.contMDiffAt (hU.mem_nhds hw)
  have hsur : Function.Surjective (mfderiv I 𝓘(ℝ,F) φ z.1) := by
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z.1)
    intro y
    obtain ⟨v, hv⟩ := honto (e y)
    exact ⟨v, e.injective hv⟩
  have h := Manifold.IsSubmersionAt.of_surjective_mfderiv (by simp) hnear hsur
  let emb : h.complement →ₗ[ℝ] E :=
    h.equiv.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ F h.complement)
  let _ : FiniteDimensional ℝ h.complement := FiniteDimensional.of_injective emb (by
    intro p q hEq
    have hpq : ((0 : F), p) = (0, q) := h.equiv.symm.injective hEq
    exact congrArg Prod.snd hpq)
  have hdimC := h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hdimC
  have hCK : Module.finrank ℝ h.complement = Module.finrank ℝ K := by omega
  have hK := h.isSubmersionAtOfComplement_complement.trans_F (ContinuousLinearEquiv.ofFinrankEq hCK)
  let a := hK.domChart.extend I
  let β := hK.codChart
  let v := hK.equiv
  let d := β 0
  let α₀ := hK.domChart.transHomeomorph (I.toHomeomorph.trans v.toHomeomorph)
  let α := α₀.restrOpen U hU
  have hz₀ := (hZ z.1 hz).mp z.2
  have hβ₀ : (0 : F) ∈ β.source := by
    simpa only [hz₀] using hK.mem_codChart_source
  have hm (w : W) (hw : w ∈ α.source) : w ∈ Z ↔ (α w).1 = d := by
    have hw₁ : w ∈ hK.domChart.source := hw.1
    have haw : w ∈ a.source := by
      change w ∈ (hK.domChart.extend I).source
      rw [OpenPartialHomeomorph.extend_source]
      exact hw₁
    have hfirst := hK.writtenInCharts (a.map_source haw)
    change β (φ (a.symm (a w))) = (α w).1 at hfirst
    rw [a.left_inv haw] at hfirst
    rw [hZ w hw.2, ← hfirst]
    exact ⟨fun hw₀ ↦ congrArg β hw₀,
      fun he ↦ β.injOn (hK.source_subset_preimage_source hw₁) hβ₀ he⟩
  obtain ⟨χ, hsource, htarget, hfor, hback, hcenter⟩ :=
    exists_slice_fiber_chart α d Z hm z ⟨hK.mem_domChart_source, hz⟩
  let fwd (w : W) := (v (a w)).2
  let input (k : K) := v.symm (d, k)
  let back (k : K) := a.symm (input k)
  refine ⟨⟨χ, hcenter, fwd, back, hfor, hback, ?_, ?_⟩⟩
  · intro w hw
    rw [hsource] at hw
    have ha : ContMDiffAt I 𝓘(ℝ,E) ∞ a w.1 :=
      OpenPartialHomeomorph.contMDiffAt_extend hK.domChart_mem_maximalAtlas hw.1
    have hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,K) ∞ (fun u : E ↦ (v u).2) :=
      (contDiff_snd.comp v.contDiff).contMDiff
    exact (hv _).comp w.1 ha
  · intro k hk
    rw [htarget] at hk
    have hy : input k ∈ I '' hK.domChart.target :=
      ⟨I.toHomeomorph.symm (input k), hk.1, I.toHomeomorph.apply_symm_apply _⟩
    have hopen : IsOpen (I '' hK.domChart.target) := by
      rw [← hK.domChart.extend_target' (I := I)]
      exact hK.domChart.isOpen_extend_target
    have hbackAt := (contMDiffOn_extend_symm hK.domChart_mem_maximalAtlas).contMDiffAt
      (hopen.mem_nhds hy)
    have hinput : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ input :=
      (v.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    exact hbackAt.comp k (hinput k)

/-- A subset locally cut out by smooth regular equations inherits a smooth atlas on its
subspace topology. The inclusion is smooth and its derivative is injective at every point. -/
theorem exists_chartedSpace_of_locally_regular_zero_set
    {E F K H W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
    (Z : Set W)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ K)
    (hlocal : ∀ z : ↥Z, ∃ U : Set W, ∃ φ : W → F,
      IsOpen U ∧ (z : W) ∈ U ∧ ContMDiffOn I 𝓘(ℝ, F) ∞ φ U ∧
      Function.Surjective (mvfderiv I φ (z : W)) ∧
      ∀ w ∈ U, w ∈ Z ↔ φ w = 0) :
    ∃ cs : ChartedSpace K ↥Z,
      letI := cs
      IsManifold 𝓘(ℝ, K) ∞ ↥Z ∧
      ContMDiff 𝓘(ℝ, K) I ∞ (Subtype.val : ↥Z → W) ∧
      ∀ z : ↥Z, Function.Injective (mfderiv 𝓘(ℝ, K) I (Subtype.val : ↥Z → W) z) := by
  classical
  have hcharts (z : Z) : Nonempty (RegularSliceChart I Z K z) := by
    obtain ⟨U, φ, hU, hz, hφ, honto, hZ⟩ := hlocal z
    exact nonempty_regularSliceChart Z z hdim U φ hU hz hφ honto hZ
  let A (z : Z) := Classical.choice (hcharts z)
  let cs : ChartedSpace K ↥Z := {
    atlas := Set.range (fun z : Z ↦ (A z).chart)
    chartAt := fun z ↦ (A z).chart
    mem_chart_source := fun z ↦ (A z).mem_source
    chart_mem_atlas := fun z ↦ ⟨z, rfl⟩ }
  refine ⟨cs, ?_⟩
  letI : ChartedSpace K ↥Z := cs
  have hman : IsManifold 𝓘(ℝ,K) ∞ ↥Z := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩ k hk
    let a := A z
    let b := A z'
    have ht : k ∈ a.chart.target ∧ a.chart.symm k ∈ b.chart.source := hk.1
    have hb : ContMDiffAt I 𝓘(ℝ,K) ∞ b.forward (a.backward k) := by
      rw [← a.backward_eq k ht.1]
      exact b.smooth_forward _ ht.2
    have hsm := hb.comp k (a.smooth_backward k ht.1)
    have heq : (fun u : K ↦ b.chart (a.chart.symm u)) =ᶠ[𝓝 k] b.forward ∘ a.backward := by
      filter_upwards [a.chart.open_target.mem_nhds ht.1] with u hu
      exact (b.forward_eq _).trans (congrArg b.forward (a.backward_eq u hu))
    exact ((contMDiffAt_iff_contDiffAt.mp hsm).congr_of_eventuallyEq heq).contDiffWithinAt
  letI : IsManifold 𝓘(ℝ,K) ∞ ↥Z := hman
  have hval : ContMDiff 𝓘(ℝ,K) I ∞ (Subtype.val : ↥Z → W) := by
    intro z
    let a := A z
    have hχ : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ a.chart z :=
      contMDiffAt_extChartAt (I := 𝓘(ℝ,K)) (x := z)
    have hb := (a.smooth_backward (a.chart z) (a.chart.map_source a.mem_source)).comp z hχ
    apply hb.congr_of_eventuallyEq
    filter_upwards [a.chart.open_source.mem_nhds a.mem_source] with u hu
    exact (congrArg (Subtype.val : ↥Z → W) (a.chart.left_inv hu)).symm.trans
      (a.backward_eq (a.chart u) (a.chart.map_source hu))
  refine ⟨hman, hval, ?_⟩
  intro z
  let a := A z
  have heq : a.forward ∘ (Subtype.val : ↥Z → W) = (extChartAt 𝓘(ℝ,K) z : ↥Z → K) :=
    funext fun w ↦ (a.forward_eq w).symm
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) (a.forward ∘ (Subtype.val : ↥Z → W)) z) := by
    rw [heq]
    exact (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ,K)) (x := z)
      (mem_extChartAt_source (I := 𝓘(ℝ,K)) z)).injective
  have hp := (a.smooth_forward z a.mem_source).mdifferentiableAt (by simp)
  have hv := (hval z).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hp hv] at hinj
  intro v w hvw
  exact hinj (congrArg (mfderiv I 𝓘(ℝ,K) a.forward z.1) hvw)

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

open Set Filter Manifold
open scoped Manifold

local notation "CutLine" => EuclideanSpace ℝ (Fin 1)

private def cutLineEquiv : ℝ ≃L[ℝ] CutLine :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

private def cutAtlasChart {D H W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W]
    {I : ModelWithCorners ℝ D H} (a : OpenPartialHomeomorph W H)
    (ha : a ∈ IsManifold.maximalAtlas I ∞ W) : PartialDiffeomorph I I W H ∞ where
  toPartialEquiv := a.toPartialEquiv
  open_source := a.open_source
  open_target := a.open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha

private def cutLinearChart {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : D ≃L[ℝ] F) : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,F) D F ∞ where
  toPartialEquiv := e.toEquiv.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := e.contDiff.contMDiff.contMDiffOn
  contMDiffOn_invFun := e.symm.contDiff.contMDiff.contMDiffOn

private def cutReflection (b : ℝ) : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞ where
  toPartialEquiv :=
    let e : ℝ ≃ ℝ := {
      toFun := fun r ↦ b - r
      invFun := fun r ↦ b - r
      left_inv := fun r ↦ sub_sub_cancel b r
      right_inv := fun r ↦ sub_sub_cancel b r }
    e.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
  contMDiffOn_invFun := (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn

/-- At a regular point of a function on a curve, the function itself is a local coordinate. -/
private theorem cut_regular_coordinate {W : Type*} [TopologicalSpace W] [ChartedSpace CutLine W]
    [IsManifold (𝓡 1) ∞ W] (f : W → ℝ) (hf : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ f)
    (w : W) (hw : mvfderiv (𝓡 1) f w ≠ 0) :
    ∃ a : PartialDiffeomorph (𝓡 1) 𝓘(ℝ,ℝ) W ℝ ∞, w ∈ a.source ∧ Set.EqOn a f a.source := by
  classical
  have hne : (mvfderiv (𝓡 1) f w).toLinearMap ≠ 0 := by
    intro h
    exact hw (ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h v)
  have hs : Function.Surjective (mvfderiv (𝓡 1) f w) :=
    surjective_of_nonzero_of_finrank_eq_one (f := (mvfderiv (𝓡 1) f w).toLinearMap)
      (Module.finrank_self ℝ) hne
  have hsur : Function.Surjective (mfderiv (𝓡 1) 𝓘(ℝ,ℝ) f w) := by
    let l := NormedSpace.fromTangentSpace (𝕜 := ℝ) (f w)
    intro y
    obtain ⟨v, hv⟩ := hs (l y)
    exact ⟨v, l.injective hv⟩
  have h := Manifold.IsSubmersionAt.of_surjective_mfderiv (by simp)
    (Filter.Eventually.of_forall hf) hsur
  let emb : h.complement →ₗ[ℝ] CutLine :=
    h.equiv.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ ℝ h.complement)
  let _ : FiniteDimensional ℝ h.complement := FiniteDimensional.of_injective emb (by
    intro p q he
    have hpq : ((0 : ℝ), p) = (0, q) := h.equiv.symm.injective he
    exact congrArg Prod.snd hpq)
  have hdim := h.equiv.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self] at hdim
  have hc : Module.finrank ℝ h.complement = 0 := by omega
  let _ : Subsingleton h.complement := Module.finrank_zero_iff.mp hc
  let _ : Unique h.complement := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let l := h.equiv.trans (ContinuousLinearEquiv.prodUnique ℝ ℝ h.complement)
  let a := ((cutAtlasChart h.domChart h.domChart_mem_maximalAtlas).trans (cutLinearChart l)).trans
    (cutAtlasChart h.codChart h.codChart_mem_maximalAtlas).symm
  have hcoord (x : W) (hx : x ∈ h.domChart.source) :
      l (h.domChart x) = h.codChart (f x) := by
    let e := h.domChart.extend (𝓡 1)
    have hxe : x ∈ e.source := by
      change x ∈ (h.domChart.extend (𝓡 1)).source
      rw [OpenPartialHomeomorph.extend_source]
      exact hx
    have he := h.writtenInCharts (e.map_source hxe)
    change h.codChart (f (e.symm (e x))) = l (h.domChart x) at he
    rw [e.left_inv hxe] at he
    exact he.symm
  have hdom := h.mem_domChart_source
  have htar : l (h.domChart w) ∈ h.codChart.target := by
    rw [hcoord w hdom]
    exact h.codChart.map_source h.mem_codChart_source
  refine ⟨a, ⟨⟨hdom, Set.mem_univ _⟩, htar⟩, ?_⟩
  intro x hx
  have hx' : x ∈ h.domChart.source := hx.1.1
  change h.codChart.symm (l (h.domChart x)) = f x
  rw [hcoord x hx', h.codChart.left_inv (h.source_subset_preimage_source hx')]

/-- Choose an ordinary smooth ambient coordinate and a neighborhood on which the cut is its
nonnegative side. The value at the center records whether the center is an endpoint. -/
private theorem cut_signed_coordinate {W : Type*} [TopologicalSpace W] [ChartedSpace CutLine W]
    [IsManifold (𝓡 1) ∞ W] (f : W → ℝ) (hf : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ f)
    (hreg : ∀ w, f w = 0 ∨ f w = 1 → mvfderiv (𝓡 1) f w ≠ 0)
    (z : ↥(f ⁻¹' Set.Icc (0 : ℝ) 1)) :
    ∃ a : PartialDiffeomorph (𝓡 1) 𝓘(ℝ,ℝ) W ℝ ∞, ∃ O : Set W,
      IsOpen O ∧ z.1 ∈ a.source ∩ O ∧
      (∀ w ∈ a.source ∩ O, f w ∈ Set.Icc (0 : ℝ) 1 ↔ 0 ≤ a w) ∧
      (a z.1 = 0 ↔ f z.1 = 0 ∨ f z.1 = 1) := by
  classical
  by_cases hl : f z.1 = 0
  · obtain ⟨a, ha, he⟩ := cut_regular_coordinate f hf z.1 (hreg _ (Or.inl hl))
    refine ⟨a, f ⁻¹' Set.Iio 1, isOpen_Iio.preimage hf.continuous, ⟨ha, ?_⟩, ?_, ?_⟩
    · change f z.1 < 1
      rw [hl]
      exact zero_lt_one
    · intro w hw
      rw [he hw.1]
      exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, le_of_lt hw.2⟩⟩
    · exact ⟨fun _ ↦ Or.inl hl, fun _ ↦ (he ha).trans hl⟩
  by_cases hr : f z.1 = 1
  · obtain ⟨a, ha, he⟩ := cut_regular_coordinate f hf z.1 (hreg _ (Or.inr hr))
    let b := a.trans (cutReflection 1)
    have href : a z.1 ∈ (cutReflection 1).source := by
      change a z.1 ∈ (Set.univ : Set ℝ)
      exact Set.mem_univ _
    refine ⟨b, f ⁻¹' Set.Ioi 0, isOpen_Ioi.preimage hf.continuous,
      ⟨⟨ha, href⟩, ?_⟩, ?_, ?_⟩
    · change 0 < f z.1
      rw [hr]
      exact zero_lt_one
    · intro w hw
      change (0 ≤ f w ∧ f w ≤ 1) ↔ 0 ≤ 1 - a w
      rw [he hw.1.1, sub_nonneg]
      exact ⟨And.right, fun ht ↦ ⟨le_of_lt hw.2, ht⟩⟩
    · refine ⟨fun _ ↦ Or.inr hr, fun _ ↦ ?_⟩
      change 1 - a z.1 = 0
      rw [he ha, hr, sub_self]
  let c := chartAt CutLine z.1
  let b := (cutAtlasChart c (IsManifold.chart_mem_maximalAtlas (I := 𝓡 1) z.1)).trans
    (cutLinearChart cutLineEquiv.symm)
  let a := b.trans (cutReflection (b z.1 + 1))
  have href : b z.1 ∈ (cutReflection (b z.1 + 1)).source := by
    change b z.1 ∈ (Set.univ : Set ℝ)
    exact Set.mem_univ _
  have ha : z.1 ∈ a.source :=
    ⟨⟨mem_chart_source CutLine z.1, Set.mem_univ _⟩, href⟩
  have hcenter : a z.1 = 1 := by
    change (b z.1 + 1) - b z.1 = 1
    ring
  let O := (f ⁻¹' Set.Ioo (0 : ℝ) 1) ∩ (a.source ∩ (a ⁻¹' Set.Ioi (0 : ℝ)))
  have hO : IsOpen O := (isOpen_Ioo.preimage hf.continuous).inter
    (a.contMDiffOn.continuousOn.isOpen_inter_preimage a.open_source isOpen_Ioi)
  have hzc : f z.1 ∈ Set.Icc (0 : ℝ) 1 := z.2
  have hzO : z.1 ∈ O := ⟨⟨lt_of_le_of_ne hzc.1 (Ne.symm hl), lt_of_le_of_ne hzc.2 hr⟩,
    ha, (show 0 < a z.1 by rw [hcenter]; exact zero_lt_one)⟩
  refine ⟨a, O, hO, ⟨ha, hzO⟩, ?_, ?_⟩
  · intro w hw
    exact ⟨fun _ ↦ le_of_lt hw.2.2.2, fun _ ↦ ⟨le_of_lt hw.2.1.1, le_of_lt hw.2.1.2⟩⟩
  · rw [hcenter]
    exact ⟨fun h ↦ (one_ne_zero h).elim, fun h ↦ h.elim (fun h₀ ↦ (hl h₀).elim)
      (fun h₁ ↦ (hr h₁).elim)⟩

private structure CutHalfChart {W : Type*} [TopologicalSpace W] [ChartedSpace CutLine W]
    (V : Set W) (z : V) where
  chart : OpenPartialHomeomorph V (EuclideanHalfSpace 1)
  mem_source : z ∈ chart.source
  forward : W → CutLine
  backward : CutLine → W
  forward_eq : ∀ u ∈ chart.source, (𝓡∂ 1) (chart u) = forward u.1
  backward_eq : ∀ y ∈ chart.target, (chart.symm y).1 = backward ((𝓡∂ 1) y)
  smooth_forward : ∀ u ∈ chart.source, ContMDiffAt (𝓡 1) (𝓡 1) ∞ forward u.1
  smooth_backward : ∀ y ∈ chart.target, ContMDiffAt (𝓡 1) (𝓡 1) ∞ backward ((𝓡∂ 1) y)

/-- Restrict the signed coordinate to the cut, using the given point only for the inverse
outside its target. Both open sets have the topology inherited from their original spaces. -/
private theorem cut_half_chart {W : Type*} [TopologicalSpace W] [ChartedSpace CutLine W]
    [IsManifold (𝓡 1) ∞ W] (f : W → ℝ) (hf : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ f)
    (hreg : ∀ w, f w = 0 ∨ f w = 1 → mvfderiv (𝓡 1) f w ≠ 0)
    (z : ↥(f ⁻¹' Set.Icc (0 : ℝ) 1)) :
    ∃ c : CutHalfChart (f ⁻¹' Set.Icc (0 : ℝ) 1) z,
      (c.forward z.1) 0 = 0 ↔ f z.1 = 0 ∨ f z.1 = 1 := by
  classical
  let V := f ⁻¹' Set.Icc (0 : ℝ) 1
  let J := 𝓡∂ 1
  obtain ⟨a, O, hO, hz, hsign, hcenter⟩ := cut_signed_coordinate f hf hreg z
  let α := (a.toOpenPartialHomeomorph.restrOpen O hO).transHomeomorph cutLineEquiv.toHomeomorph
  let S : Set ↥V := (Subtype.val : ↥V → W) ⁻¹' α.source
  let T : Set (EuclideanHalfSpace 1) := J ⁻¹' α.target
  let q (u : ↥V) := J.symm (α u.1)
  have hside (u : W) (hu : u ∈ α.source) : u ∈ V ↔ α u ∈ Set.range J := by
    rw [show Set.range J = {v : CutLine | 0 ≤ v 0} from
      range_modelWithCornersEuclideanHalfSpace 1]
    exact hsign u hu
  have hfor (u : ↥V) (hu : u ∈ S) : J (q u) = α u.1 :=
    J.right_inv ((hside u.1 hu).mp u.2)
  have hq (u : ↥V) (hu : u ∈ S) : q u ∈ T := by
    change J (q u) ∈ α.target
    rw [hfor u hu]
    exact α.map_source hu
  have hback (y : EuclideanHalfSpace 1) (hy : y ∈ T) : α.symm (J y) ∈ V := by
    apply (hside _ (α.map_target hy)).mpr
    rw [α.right_inv hy]
    exact Set.mem_range_self _
  let g₀ (y : ↥T) : ↥V := ⟨α.symm (J y.1), hback y.1 y.2⟩
  let g (y : EuclideanHalfSpace 1) : ↥V := if h : y ∈ T then g₀ ⟨y, h⟩ else z
  have hgval (y : EuclideanHalfSpace 1) (hy : y ∈ T) : (g y).1 = α.symm (J y) := by
    simp only [g, dite_eq_left hy, g₀]
  have hg₀ : Continuous g₀ :=
    (α.continuousOn_symm.comp_continuous (f := fun y : ↥T ↦ J y.1)
      (J.continuous.comp continuous_subtype_val) (fun y ↦ y.2)).subtype_mk _
  have hg : ContinuousOn g T := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : T.domRestrict g = g₀ := by
      funext y
      change (if h : y.1 ∈ T then g₀ ⟨y.1, h⟩ else z) = g₀ y
      rw [dite_eq_left y.2]
    rw [heq]
    exact hg₀
  let χ : OpenPartialHomeomorph V (EuclideanHalfSpace 1) := {
    toFun := q
    invFun := g
    source := S
    target := T
    map_source' := fun {u} hu ↦ hq u hu
    map_target' := by
      intro y hy
      change (g y).1 ∈ α.source
      rw [hgval y hy]
      exact α.map_target hy
    left_inv' := by
      intro u hu
      apply Subtype.ext
      rw [hgval (q u) (hq u hu), hfor u hu, α.left_inv hu]
    right_inv' := by
      intro y hy
      change J.symm (α (g y).1) = y
      rw [hgval y hy, α.right_inv hy, J.left_inv]
    open_source := α.open_source.preimage continuous_subtype_val
    open_target := α.open_target.preimage J.continuous
    continuousOn_toFun := J.continuous_symm.comp_continuousOn
      (α.continuousOn.comp (continuous_subtype_val.continuousOn :
        ContinuousOn (Subtype.val : ↥V → W) S) (fun {_} hu ↦ hu))
    continuousOn_invFun := hg }
  have hs₁ (u : ↥V) (hu : u ∈ χ.source) :
      ContMDiffAt (𝓡 1) (𝓡 1) ∞ (α : W → CutLine) u.1 := by
    have ht : u.1 ∈ a.source := hu.1
    exact (cutLineEquiv.contDiff.contMDiff (a u.1)).comp u.1
      (a.contMDiffOn.contMDiffAt (a.open_source.mem_nhds ht))
  have hs₂ (y : EuclideanHalfSpace 1) (hy : y ∈ χ.target) :
      ContMDiffAt (𝓡 1) (𝓡 1) ∞ (α.symm : CutLine → W) (J y) := by
    have ht : cutLineEquiv.symm (J y) ∈ a.target := hy.1
    exact (a.symm.contMDiffOn.contMDiffAt (a.open_target.mem_nhds ht)).comp (J y)
      (cutLineEquiv.symm.contDiff.contMDiff (J y))
  exact ⟨⟨χ, hz, α, α.symm, hfor, hgval, hs₁, hs₂⟩, hcenter⟩

/-- Cutting a smooth curve at two regular levels gives a smooth manifold with boundary
on the original interval-preimage subtype. Its boundary is exactly the two level sets. -/
theorem exists_chartedSpace_regular_Icc_preimage {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) W] [IsManifold (𝓡 1) ∞ W]
    (f : W → ℝ) (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ w, f w = 0 ∨ f w = 1 → mvfderiv (𝓡 1) f w ≠ 0) :
    let V := f ⁻¹' Set.Icc (0 : ℝ) 1
    ∃ cs : ChartedSpace (EuclideanHalfSpace 1) ↥V,
      letI := cs
      IsManifold (𝓡∂ 1) ∞ ↥V ∧
      ContMDiff (𝓡∂ 1) (𝓡 1) ∞ (Subtype.val : ↥V → W) ∧
      (∀ z : ↥V, Function.Injective (mfderiv (𝓡∂ 1) (𝓡 1) (Subtype.val : ↥V → W) z)) ∧
      (𝓡∂ 1).boundary ↥V = {z : ↥V | f z.val = 0 ∨ f z.val = 1} := by
  classical
  intro V
  let J := 𝓡∂ 1
  let A (z : ↥V) := Classical.choose (cut_half_chart f hf hreg z)
  have hcenter (z : ↥V) : (A z).forward z.1 0 = 0 ↔ f z.1 = 0 ∨ f z.1 = 1 :=
    Classical.choose_spec (cut_half_chart f hf hreg z)
  let cs : ChartedSpace (EuclideanHalfSpace 1) ↥V := {
    atlas := Set.range fun z : ↥V ↦ (A z).chart
    chartAt := fun z ↦ (A z).chart
    mem_chart_source := fun z ↦ (A z).mem_source
    chart_mem_atlas := fun z ↦ ⟨z, rfl⟩ }
  refine ⟨cs, ?_⟩
  let _ : ChartedSpace (EuclideanHalfSpace 1) ↥V := cs
  have hman : IsManifold J ∞ ↥V := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
    let a := A z
    let b := A z'
    let D := J.symm ⁻¹' (a.chart.symm.trans b.chart).source ∩ Set.range J
    have hs (y : CutLine) (hy : y ∈ D) :
        J (b.chart (a.chart.symm (J.symm y))) = b.forward (a.backward y) := by
      have h₁ : J.symm y ∈ a.chart.target := hy.1.1
      have h₂ : a.chart.symm (J.symm y) ∈ b.chart.source := hy.1.2
      rw [b.forward_eq _ h₂, a.backward_eq _ h₁, J.right_inv hy.2]
    intro y hy
    have hy' : y ∈ D := hy
    have h₁ : J.symm y ∈ a.chart.target := hy'.1.1
    have h₂ : a.chart.symm (J.symm y) ∈ b.chart.source := hy'.1.2
    have hback := a.smooth_backward _ h₁
    rw [J.right_inv hy'.2] at hback
    have hfor := b.smooth_forward _ h₂
    rw [a.backward_eq _ h₁, J.right_inv hy'.2] at hfor
    have hsm := contMDiffAt_iff_contDiffAt.mp (hfor.comp y hback)
    exact hsm.contDiffWithinAt.congr_of_mem hs hy'
  let _ : IsManifold J ∞ ↥V := hman
  have hval : ContMDiff J (𝓡 1) ∞ (Subtype.val : ↥V → W) := by
    intro z
    let a := A z
    have hχ : ContMDiffAt J (𝓡 1) ∞ (extChartAt J z) z := contMDiffAt_extChartAt
    have hb := (a.smooth_backward (a.chart z) (a.chart.map_source a.mem_source)).comp z hχ
    apply hb.congr_of_eventuallyEq
    filter_upwards [a.chart.open_source.mem_nhds a.mem_source] with y hy
    exact (congrArg (Subtype.val : ↥V → W) (a.chart.left_inv hy)).symm.trans
      (a.backward_eq _ (a.chart.map_source hy))
  refine ⟨hman, hval, ?_, ?_⟩
  · intro z
    let a := A z
    have heq : (extChartAt J z : ↥V → CutLine) =ᶠ[𝓝 z] a.forward ∘ (Subtype.val : ↥V → W) := by
      filter_upwards [a.chart.open_source.mem_nhds a.mem_source] with u hu
      exact a.forward_eq u hu
    have hc := (isInvertible_mfderiv_extChartAt (I := J) (x := z)
      (mem_extChartAt_source (I := J) z)).injective
    have hg := heq.mfderiv_eq (I := J) (I' := 𝓡 1)
    have hp := (a.smooth_forward z a.mem_source).mdifferentiableAt (by simp)
    rw [mfderiv_comp z hp ((hval z).mdifferentiableAt (by simp))] at hg
    intro u v huv
    apply hc
    rw [hg]
    exact congrArg (tangentSpaceCast (𝓡 1) (a.forward z.1) ((extChartAt J z) z))
      (congrArg (mfderiv (𝓡 1) (𝓡 1) a.forward z.1) huv)
  · ext z
    change extChartAt J z z ∈ frontier (Set.range (𝓡∂ 1)) ↔ _
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = (J ((A z).chart z)) 0 ↔ _
    rw [(A z).forward_eq z (A z).mem_source]
    exact eq_comm.trans (hcenter z)

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

open Set Filter Manifold
open scoped Manifold

/-- In equal dimensions the complement in submersion coordinates is trivial, so the
map itself agrees with a partial diffeomorphism. Both charts retain their original models. -/
private theorem continuation_regular_coordinate
    {E F H JH W N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace JH] [TopologicalSpace W] [TopologicalSpace N]
    [ChartedSpace H W] [ChartedSpace JH N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F JH}
    [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ W] [IsManifold J ∞ N]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (f : W → N) (hf : ContMDiff I J ∞ f) (w : W)
    (hs : Function.Surjective (mfderiv I J f w)) :
    ∃ a : PartialDiffeomorph I J W N ∞, w ∈ a.source ∧ Set.EqOn a f a.source := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := Manifold.IsSubmersionAt.of_surjective_mfderiv (by simp)
    (Filter.Eventually.of_forall hf) hs
  let emb : h.complement →ₗ[ℝ] E :=
    h.equiv.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ F h.complement)
  let _ : FiniteDimensional ℝ h.complement := FiniteDimensional.of_injective emb (by
    intro u v huv
    have he : ((0 : F),u) = (0,v) := h.equiv.symm.injective huv
    exact congrArg Prod.snd he)
  have hdim' := h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hdim'
  have hzero : Module.finrank ℝ h.complement = 0 := by omega
  let _ : Subsingleton h.complement := Module.finrank_zero_iff.mp hzero
  let _ : Unique h.complement := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let l := h.equiv.trans (ContinuousLinearEquiv.prodUnique ℝ F h.complement)
  let a := (cutAtlasChart h.domChart h.domChart_mem_maximalAtlas).trans
    (submersionSurj_modelPartialDiffeomorph I ∞)
  let b := (cutAtlasChart h.codChart h.codChart_mem_maximalAtlas).trans
    (submersionSurj_modelPartialDiffeomorph J ∞)
  let c := (a.trans (cutLinearChart l)).trans b.symm
  have hcoord (y : W) (hy : y ∈ h.domChart.source) : l (a y) = b (f y) := by
    let e := h.domChart.extend I
    have hey : y ∈ e.source := by
      change y ∈ (h.domChart.extend I).source
      rw [OpenPartialHomeomorph.extend_source]
      exact hy
    have hh := h.writtenInCharts (e.map_source hey)
    change b (f (e.symm (e y))) = l (a y) at hh
    rw [e.left_inv hey] at hh
    exact hh.symm
  have hw : w ∈ a.source := ⟨h.mem_domChart_source, Set.mem_univ _⟩
  have hb : f w ∈ b.source := ⟨h.mem_codChart_source, Set.mem_univ _⟩
  have htarget : l (a w) ∈ b.target := by
    rw [hcoord w h.mem_domChart_source]
    exact b.map_source hb
  refine ⟨c, ⟨⟨hw, Set.mem_univ _⟩, htarget⟩, ?_⟩
  intro y hy
  have hdom : y ∈ h.domChart.source := hy.1.1.1
  change b.symm (l (a y)) = f y
  rw [hcoord y hdom]
  exact b.left_inv ⟨h.source_subset_preimage_source hdom, Set.mem_univ _⟩

/-- The time coordinate is unchanged. The material derivative solves the second equation
after subtracting the contribution of the prescribed time velocity. -/
private theorem continuation_spacetime_chart
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (G : ℝ × M → F) (hG : ContMDiff ((𝓘(ℝ,ℝ)).prod I) 𝓘(ℝ,F) ∞ G)
    (x : M) (hx : Function.Surjective (mvfderiv I (fun y ↦ G (0,y)) x)) :
    ∃ a : PartialDiffeomorph ((𝓘(ℝ,ℝ)).prod I) ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,F))
        (ℝ × M) (ℝ × F) ∞,
      ((0 : ℝ), x) ∈ a.source ∧ Set.EqOn a (fun q : ℝ × M ↦ (q.1,G q)) a.source := by
  let Im := (𝓘(ℝ,ℝ)).prod I
  let J := (𝓘(ℝ,ℝ)).prod 𝓘(ℝ,F)
  let Φ (q : ℝ × M) := (q.1,G q)
  have hΦ : ContMDiff Im J ∞ Φ := contMDiff_fst.prodMk hG
  apply continuation_regular_coordinate (I := Im) (J := J) (by
    change Module.finrank ℝ (ℝ × E) = Module.finrank ℝ (ℝ × F)
    simp only [Module.finrank_prod, hdim]) Φ hΦ (0,x)
  have hs : Function.Surjective (mfderiv I 𝓘(ℝ,F) (fun y ↦ G (0,y)) x) := by
    let c := NormedSpace.fromTangentSpace (𝕜 := ℝ) (G (0,x))
    intro w
    obtain ⟨v,hv⟩ := hx (c w)
    exact ⟨v,c.injective hv⟩
  have hgd := (hG ((0 : ℝ),x)).mdifferentiableAt (by simp)
  let Dt := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) (fun t : ℝ ↦ G (t,x)) 0
  rintro ⟨s,w⟩
  let st : TangentSpace 𝓘(ℝ,ℝ) (0 : ℝ) := (tangentSpaceCastModel 𝓘(ℝ,ℝ) (0 : ℝ)).symm s
  let wt : TangentSpace 𝓘(ℝ,F) (G (0,x)) := (tangentSpaceCastModel 𝓘(ℝ,F) (G (0,x))).symm w
  obtain ⟨v,hv⟩ := hs (wt - Dt st)
  let u : TangentSpace Im ((0 : ℝ),x) :=
    (tangentSpaceCastModel Im ((0 : ℝ),x)).symm (s,tangentSpaceCastModel I x v)
  refine ⟨u, ?_⟩
  change mfderiv Im J (fun q : ℝ × M ↦ (q.1,G q)) (0,x) u = (s,w)
  rw [mfderiv_prodMk mdifferentiableAt_fst hgd]
  apply Prod.ext
  · change mfderiv Im 𝓘(ℝ,ℝ) Prod.fst (0,x) u = st
    rw [mfderiv_fst] <;> rfl
  · change mfderiv Im 𝓘(ℝ,F) G (0,x) u = wt
    calc
      _ = Dt st + mfderiv I 𝓘(ℝ,F) (fun y ↦ G (0,y)) x v :=
        mfderiv_prod_eq_add_apply (I := 𝓘(ℝ,ℝ)) (I' := I) (I'' := 𝓘(ℝ,F))
          (f := G) (p := ((0 : ℝ),x)) (v := u) hgd
      _ = wt := by rw [hv]; abel

/-- Restrict the material variable to the compact set only for the proper-map argument.
Local smooth coordinates are supplied in the ambient manifold. -/
private theorem continuation_fiber_sizes
    {M F : Type*} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup F]
    (K : Set M) (hK : IsCompact K) (G : ℝ × M → F) (hG : Continuous G)
    (hint : ∀ x ∈ K, G (0,x) = 0 → x ∈ interior K)
    (hlocal : ∀ x ∈ K, G (0,x) = 0 →
      ∃ a : OpenPartialHomeomorph (ℝ × M) (ℝ × F), ((0 : ℝ),x) ∈ a.source ∧
        Set.EqOn a (fun q : ℝ × M ↦ (q.1,G q)) a.source) :
    let Z (t : ℝ) : Set M := {x | x ∈ K ∧ G (t,x) = 0}
    (Z 0).Finite ∧ ∀ᶠ t in 𝓝 (0 : ℝ), Nonempty (↥(Z 0) ≃ ↥(Z t)) := by
  classical
  let Z (t : ℝ) : Set M := {x | x ∈ K ∧ G (t,x) = 0}
  let k : ℝ × ↥K → ℝ × M := Prod.map id Subtype.val
  let Φ (q : ℝ × M) := (q.1,G q)
  let H := Φ ∘ k
  let p₀ : ℝ × F := (0,0)
  let C : Set (ℝ × ↥K) := H ⁻¹' {p₀}
  let V : Set (ℝ × M) := Prod.snd ⁻¹' interior K
  let U : Set (ℝ × ↥K) := k ⁻¹' V
  have hkemb : Topology.IsEmbedding k :=
    Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
  have hV : IsOpen V := isOpen_interior.preimage continuous_snd
  have hU : IsOpen U := hV.preimage hkemb.continuous
  have hvRange : Set.range (U.domRestrict k) = V := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact p.property
    · intro hz
      refine ⟨⟨(z.1,⟨z.2,interior_subset hz⟩), ?_⟩, ?_⟩
      · exact hz
      · exact Prod.ext rfl rfl
  have hke : Topology.IsOpenEmbedding (U.domRestrict k) :=
    ⟨hkemb.comp Topology.IsEmbedding.subtypeVal, by rw [hvRange]; exact hV⟩
  have hkl : IsLocalHomeomorphOn k C := by
    apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict (s := C) (f := k)).2
    rintro ⟨t,x⟩ hp
    change (t,G (t,x.val)) = ((0 : ℝ),(0 : F)) at hp
    have ht : t = 0 := congrArg Prod.fst hp
    subst t
    exact ⟨U, hU.mem_nhds (hint x x.property (congrArg Prod.snd hp)), hke⟩
  have hΦl : IsLocalHomeomorphOn Φ (k '' C) := by
    apply IsLocalHomeomorphOn.mk
    rintro _ ⟨⟨t,x⟩, hp, rfl⟩
    change (t,G (t,x.val)) = ((0 : ℝ),(0 : F)) at hp
    have ht : t = 0 := congrArg Prod.fst hp
    subst t
    obtain ⟨a,ha,he⟩ := hlocal x x.property (congrArg Prod.snd hp)
    exact ⟨a,ha,he.symm⟩
  have hHl : IsLocalHomeomorphOn H C := hΦl.comp hkl (Set.mapsTo_image k C)
  have hb (p : ℝ × ↥K) (hp : p ∈ C) :
      ∃ a : OpenPartialHomeomorph (ℝ × ↥K) (ℝ × F), p ∈ a.source ∧ ⇑a = H := by
    obtain ⟨a,ha,he⟩ := hHl p hp
    exact ⟨a,ha,he.symm⟩
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have hH : Continuous H := continuous_fst.prodMk (hG.comp hkemb.continuous)
  have hp : IsProperMap H := isProperMap_of_comp_of_t2 hH continuous_fst
    (show IsProperMap ((Prod.fst : ℝ × F → ℝ) ∘ H) from isProperMap_fst_of_compactSpace)
  have hf : C.Finite := (hp.isCompact_preimage (isCompact_singleton (x := p₀))).finite
    (IsDiscrete.of_openPartialHomeomorph H Set.Subset.rfl hb)
  have hcov : IsEvenlyCovered H p₀ ↥C := hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph hf hb
  let e (t : ℝ) : ↥(Z t) ≃ ↥(H ⁻¹' {(t,(0 : F))}) := {
    toFun := fun x ↦ ⟨(t,⟨x.val,x.property.1⟩), Prod.ext rfl x.property.2⟩
    invFun := fun p ↦ ⟨p.val.2.val,p.val.2.property, by
      have he : (p.val.1,G (p.val.1,p.val.2.val)) = (t,(0 : F)) := p.property
      exact (congrArg (fun u : ℝ ↦ G (u,p.val.2.val)) (congrArg Prod.fst he).symm).trans
        (congrArg Prod.snd he)⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun p ↦ Subtype.ext (Prod.ext (congrArg Prod.fst
      (show (p.val.1,G (p.val.1,p.val.2.val)) = (t,(0 : F)) from p.property)).symm rfl) }
  letI : Finite ↥C := hf
  have hfin : (Z 0).Finite := Finite.of_equiv ↥C (e 0).symm
  refine ⟨hfin, ?_⟩
  obtain ⟨hd,W,hw,hW,hHW,l,hl⟩ := hcov
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (t,(0 : F)) ∈ W :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds hw)
  filter_upwards [hnear] with t ht
  have hc : IsEvenlyCovered H (t,(0 : F)) ↥C := ⟨hd,W,ht,hW,hHW,l,hl⟩
  exact ⟨(e 0).trans (hc.fiberHomeomorph.toEquiv.trans (e t).symm)⟩

/-- All zeros in the compact set remain interior regular zeros and form the same
smoothly parametrized family for sufficiently small times. -/
theorem exists_smooth_regular_zero_continuation_on_compact_set
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (K : Set M) (hK : IsCompact K) (G : ℝ × M → F)
    (hG : ContMDiff ((𝓘(ℝ,ℝ)).prod I) 𝓘(ℝ,F) ∞ G)
    (hreg : ∀ x ∈ K, G (0,x) = 0 → x ∈ interior K ∧
      Function.Surjective (mvfderiv I (fun y ↦ G (0,y)) x)) :
    let Z₀ : Set M := {x | x ∈ K ∧ G (0,x) = 0}
    Z₀.Finite ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ β : ↥Z₀ → ℝ → M,
      (∀ z, β z 0 = z.val ∧ ContMDiffOn 𝓘(ℝ,ℝ) I ∞ (β z) (Set.Ioo (-ε) ε)) ∧
      ∀ t ∈ Set.Ioo (-ε) ε, Set.BijOn (fun z : ↥Z₀ ↦ β z t) Set.univ
        {x : M | x ∈ K ∧ G (t,x) = 0} ∧
        ∀ x ∈ K, G (t,x) = 0 → x ∈ interior K ∧
          Function.Bijective (mvfderiv I (fun y ↦ G (t,y)) x) := by
  classical
  let Im := (𝓘(ℝ,ℝ)).prod I
  let J := (𝓘(ℝ,ℝ)).prod 𝓘(ℝ,F)
  let Z (t : ℝ) : Set M := {x | x ∈ K ∧ G (t,x) = 0}
  let Φ (q : ℝ × M) := (q.1,G q)
  have hlocal (z : ↥(Z 0)) :
      ∃ e : PartialDiffeomorph Im J (ℝ × M) (ℝ × F) ∞,
        ((0 : ℝ),z.val) ∈ e.source ∧ Set.EqOn e Φ e.source :=
    continuation_spacetime_chart hdim G hG z.val (hreg z.val z.property.1 z.property.2).2
  choose e he heq using hlocal
  obtain ⟨hfin,hcover⟩ := continuation_fiber_sizes K hK G hG.continuous
    (fun x hx hz ↦ (hreg x hx hz).1) (by
      intro x hx hz
      let z : ↥(Z 0) := ⟨x,hx,hz⟩
      exact ⟨(e z).toOpenPartialHomeomorph,he z,heq z⟩)
  let line (t : ℝ) : ℝ × F := (t,0)
  have hline : ContMDiff 𝓘(ℝ,ℝ) J ∞ line := contMDiff_id.prodMk contMDiff_const
  let β (z : ↥(Z 0)) (t : ℝ) := ((e z).symm (line t)).2
  have hc (z : ↥(Z 0)) : (e z) (0,z.val) = line 0 :=
    (heq z (he z)).trans (Prod.ext rfl z.property.2)
  have hc' (z : ↥(Z 0)) : (e z).symm (line 0) = (0,z.val) := by
    rw [← hc z]
    exact (e z).left_inv (he z)
  have hb0 (z : ↥(Z 0)) : β z 0 = z.val := congrArg Prod.snd (hc' z)
  have hchartreg (z : ↥(Z 0)) (r : ℝ) (y : M) (hp : (r,y) ∈ (e z).source) :
      Function.Bijective (mvfderiv I (fun u ↦ G (r,u)) y) := by
    have hloc := (e z).isLocalDiffeomorphAt Im J ∞ hp
    have hontoChart : Function.Surjective (mfderiv Im J (e z) (r,y)) :=
      (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective
    have hnear : Φ =ᶠ[𝓝 (r,y)] ⇑(e z) :=
      Filter.eventuallyEq_of_mem ((e z).open_source.mem_nhds hp) (heq z).symm
    have honto : Function.Surjective (mfderiv Im J Φ (r,y)) := by
      rw [hnear.mfderiv_eq (I := Im) (I' := J)]
      exact (tangentSpaceCast J ((e z) (r,y)) (Φ (r,y))).surjective.comp hontoChart
    have hd := (hG (r,y)).mdifferentiableAt (by simp)
    let ct := tangentSpaceCastModel 𝓘(ℝ,ℝ) r
    let cx := tangentSpaceCastModel I y
    let cf := NormedSpace.fromTangentSpace (𝕜 := ℝ) (G (r,y))
    let cin := tangentSpaceCastModel Im (r,y)
    let cout := tangentSpaceCastModel J (Φ (r,y))
    have hs : Function.Surjective (mvfderiv I (fun u ↦ G (r,u)) y) := by
      intro w
      let target : ℝ × F := (0,w)
      obtain ⟨v,hv⟩ := honto (cout.symm target)
      let st : TangentSpace 𝓘(ℝ,ℝ) r := ct.symm ((cin v).1)
      let sx : TangentSpace I y := cx.symm ((cin v).2)
      have hmodel : cout (mfderiv Im J Φ (r,y) v) = target :=
        (congrArg cout hv).trans (cout.apply_symm_apply target)
      change cout (mfderiv Im J (fun q : ℝ × M ↦ (q.1,G q)) (r,y) v) = target at hmodel
      rw [mfderiv_prodMk mdifferentiableAt_fst hd] at hmodel
      have htime := congrArg (fun p : ℝ × F ↦ p.1) hmodel
      change ct (mfderiv Im 𝓘(ℝ,ℝ) Prod.fst (r,y) v) = 0 at htime
      rw [mfderiv_fst] at htime
      have hm : (cin v).1 = 0 := htime
      have hst : st = 0 := by change ct.symm ((cin v).1) = 0; rw [hm, map_zero]
      have hval := congrArg (fun p : ℝ × F ↦ p.2) hmodel
      change cf (mfderiv Im 𝓘(ℝ,F) G (r,y) v) = w at hval
      have hsplit : mfderiv Im 𝓘(ℝ,F) G (r,y) v =
          mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) (fun t : ℝ ↦ G (t,y)) r st +
          mfderiv I 𝓘(ℝ,F) (fun u ↦ G (r,u)) y sx :=
        mfderiv_prod_eq_add_apply (I := 𝓘(ℝ,ℝ)) (I' := I) (I'' := 𝓘(ℝ,F))
          (f := G) (p := (r,y)) (v := v) hd
      rw [hsplit, hst, map_zero, zero_add] at hval
      exact ⟨sx,hval⟩
    have hdim' : Module.finrank ℝ (TangentSpace I y) = Module.finrank ℝ F :=
      cx.toLinearEquiv.finrank_eq.trans hdim
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim'
      (f := (mvfderiv I (fun u ↦ G (r,u)) y).toLinearMap)).mpr hs,hs⟩
  have hbranch (z : ↥(Z 0)) : ∃ O : Set ℝ, IsOpen O ∧ (0 : ℝ) ∈ O ∧
      ContMDiffOn 𝓘(ℝ,ℝ) I ∞ (β z) O ∧ ∀ t ∈ O,
        β z t ∈ Z t ∧ β z t ∈ interior K ∧
          Function.Bijective (mvfderiv I (fun u ↦ G (t,u)) (β z t)) := by
    let D := line ⁻¹' (e z).target
    have hD : IsOpen D := (e z).open_target.preimage hline.continuous
    have h0 : (0 : ℝ) ∈ D := by
      change line 0 ∈ (e z).target
      rw [← hc z]
      exact (e z).map_source (he z)
    have hs : ContMDiffOn 𝓘(ℝ,ℝ) Im ∞ (fun t ↦ (e z).symm (line t)) D :=
      (e z).contMDiffOn_invFun.comp hline.contMDiffOn (Set.Subset.rfl)
    have hβ : ContMDiffOn 𝓘(ℝ,ℝ) I ∞ (β z) D := contMDiff_snd.comp_contMDiffOn hs
    let O := D ∩ β z ⁻¹' interior K
    refine ⟨O, hβ.continuousOn.isOpen_inter_preimage hD isOpen_interior, ⟨h0,?_⟩,
      hβ.mono Set.inter_subset_left, ?_⟩
    · change β z 0 ∈ interior K
      rw [hb0]
      exact (hreg z.val z.property.1 z.property.2).1
    · intro t ht
      have hm := (heq z ((e z).map_target ht.1)).symm.trans ((e z).right_inv ht.1)
      have htime : ((e z).symm (line t)).1 = t := congrArg Prod.fst hm
      have hz : G ((e z).symm (line t)) = 0 := congrArg Prod.snd hm
      have hp : (t,((e z).symm (line t)).2) = (e z).symm (line t) :=
        Prod.ext htime.symm rfl
      have hsrc : (t,β z t) ∈ (e z).source := by
        rw [show (t,β z t) = (e z).symm (line t) from hp]
        exact (e z).map_target ht.1
      exact ⟨⟨interior_subset ht.2,(congrArg G hp).trans hz⟩,ht.2,hchartreg z t (β z t) hsrc⟩
  choose O ho h0 hsm hm using hbranch
  letI : Finite ↥(Z 0) := hfin
  have hat (z : ↥(Z 0)) : ContinuousAt (β z) 0 :=
    ((hsm z).contMDiffAt ((ho z).mem_nhds (h0 z))).continuousAt
  have hsep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z w : ↥(Z 0), z ≠ w → β z t ≠ β w t := by
    apply Filter.eventually_all.mpr
    intro z
    apply Filter.eventually_all.mpr
    intro w
    by_cases he : z = w
    · exact Filter.Eventually.of_forall (fun _ hn ↦ (hn he).elim)
    · have hzw : β z 0 ≠ β w 0 := by
        rw [hb0 z, hb0 w]
        exact fun hh ↦ he (Subtype.ext hh)
      filter_upwards [((hat z).ne_iff_eventually_ne (hat w)).mp hzw] with t ht
      exact fun _ ↦ ht
  have hO : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : ↥(Z 0), t ∈ O z :=
    Filter.eventually_all.mpr (fun z ↦ (ho z).mem_nhds (h0 z))
  let Good (t : ℝ) := (∀ z : ↥(Z 0), t ∈ O z) ∧
    (∀ z w : ↥(Z 0), z ≠ w → β z t ≠ β w t) ∧ Nonempty (↥(Z 0) ≃ ↥(Z t))
  have hg : {t | Good t} ∈ 𝓝 (0 : ℝ) := hO.and (hsep.and hcover)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hg
  have hgood {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) : Good t :=
    hsub (by simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using ht)
  refine ⟨hfin,ε,hε,β,fun z ↦ ⟨hb0 z,(hsm z).mono (fun {_} ht ↦ (hgood ht).1 z)⟩,?_⟩
  intro t ht
  obtain ⟨hOt, hpair, ⟨e'⟩⟩ := hgood ht
  let φ : ↥(Z 0) → ↥(Z t) := fun z ↦ ⟨β z t,(hm z t (hOt z)).1⟩
  have hi : Function.Injective (fun z : ↥(Z 0) ↦ β z t) := by
    intro z w hh
    by_contra hn
    exact hpair z w hn hh
  have hi' : Function.Injective φ := by
    intro z w hh
    exact hi (congrArg (fun u : ↥(Z t) ↦ u.val) hh)
  have hsur := (Finite.injective_iff_surjective_of_equiv (f := φ) e').mp hi'
  have hbij : Set.BijOn (fun z : ↥(Z 0) ↦ β z t) Set.univ (Z t) := by
    refine ⟨?_,hi.injOn,?_⟩
    · intro z _
      exact (φ z).property
    · intro y hy
      obtain ⟨z,hz⟩ := hsur ⟨y,hy⟩
      exact ⟨z,Set.mem_univ _,congrArg (fun u : ↥(Z t) ↦ u.val) hz⟩
  refine ⟨hbij,?_⟩
  intro x hx hz
  obtain ⟨z,_,heval⟩ := hbij.surjOn (show x ∈ Z t from ⟨hx,hz⟩)
  change β z t = x at heval
  subst x
  exact (hm z t (hOt z)).2

/-- At a regular time, the zeros in a compact set continue smoothly and exhaust the
nearby zeros in that set, provided all initial zeros lie in its interior. -/
theorem exists_smooth_zero_continuation_on_compact_set
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (K : Set M) (hK : IsCompact K) (G : ℝ × M → F)
    (hG : ContMDiff ((𝓘(ℝ,ℝ)).prod I) 𝓘(ℝ,F) ∞ G)
    (hreg : ∀ x ∈ K, G (0,x) = 0 → x ∈ interior K ∧
      Function.Surjective (mvfderiv I (fun y ↦ G (0,y)) x)) :
    let Z₀ : Set M := {x | x ∈ K ∧ G (0,x) = 0}
    Z₀.Finite ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ β : ↥Z₀ → ℝ → M,
      (∀ z, β z 0 = z.val ∧ ContMDiffOn 𝓘(ℝ,ℝ) I ∞ (β z) (Set.Ioo (-ε) ε)) ∧
      ∀ t ∈ Set.Ioo (-ε) ε, Set.BijOn (fun z : ↥Z₀ ↦ β z t) Set.univ
        {x : M | x ∈ K ∧ G (t,x) = 0} := by
  obtain ⟨hfin,ε,hε,β,hβ,hwin⟩ :=
    exists_smooth_regular_zero_continuation_on_compact_set (I := I) hdim K hK G hG hreg
  exact ⟨hfin,ε,hε,β,hβ,fun t ht ↦ (hwin t ht).1⟩

end CriticalEmbedding.NewBatch10
