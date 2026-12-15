import CriticalEmbedding.Convergence.PhysicalReachedLiveDouble
import CriticalEmbedding.Convergence.PhysicalReachedRadialCoefficients
import CriticalEmbedding.Convergence.PhysicalReachedOffsetAndMovement
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-! Keep both measured masks tied to the original physical first letter.
Neither a made-up phase on the outer collar nor a new register is needed. -/
noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open Correction.Phase1
universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
local notation "Pos" => {u:ℝ // 0<u}

theorem measured_folded_mask_read
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key «ι» n M)
    («D» : MixedIntegerWord Key «ι» S F n q) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (U : MixedPhysicalWeight Key n M) (mask localMask : X → ℝ)
    (named : ∀ a, U.label a=Finsupp.single (Sum.inl a.val) 1) :
    let L := site.withMaterialPhases phase wave
    let e := site.chart «D».source
    let rows := fun μ ↦ («D».withFoldedSource tensor L U U U 0 μ).forcing
    ∀ cover : MixedPrimaryCover L U, ∀ a : Fin U.weight.count,
      «D».source = cover.source a →
      Sum.inl a.val ∈ «D».label.support →
      cover.body a ⊆ e.target →
      EqOn localMask mask (cover.body a) →
      EqOn (rows localMask).1 (rows mask).1 e.target ∧
      EqOn (rows localMask).2 (rows mask).2 e.target ∧
      ∀ k:ℕ, EqOn (iteratedFDeriv ℝ k (rows localMask).1) (iteratedFDeriv ℝ k (rows mask).1) e.target ∧
        EqOn (iteratedFDeriv ℝ k (rows localMask).2) (iteratedFDeriv ℝ k (rows mask).2) e.target := by
  classical
  intro L e rows cover a owner letter valid agree
  let query := {«D» with domain:=e.target}
  have vanish (f : X → ℝ) (x:X) (hx:x∈e.target) (off:x∉cover.body a) :
      (rows f).1 x = 0 ∧ (rows f).2 x = 0 := by
    have quiet : ¬((rows f).1 x ≠ 0 ∨ (rows f).2 x ≠ 0) := by
      intro live
      let word := query.withFoldedSource tensor L U U U 0 f
      have here : x ∈ word.body := by
        change x ∈ closure {y | y ∈ query.domain ∧ (word.forcing.1 y ≠ 0 ∨ word.forcing.2 y ≠ 0)}
        exact subset_closure ⟨hx,live⟩
      obtain ⟨p,hp,back⟩ := Endpoint.folded_primary_body_in_registered_support
        tensor site query phase wave U f named Subset.rfl cover x here hx a letter
      change (site.chart (cover.source a)).symm p = e.symm x at back
      rw [← owner] at back
      change e.symm p = e.symm x at back
      have equal := congrArg (e : M → X) back
      rw [e.right_inv (valid hp),e.right_inv hx] at equal
      exact off (equal ▸ hp)
    exact ⟨Classical.byContradiction fun h ↦ quiet (.inl h),Classical.byContradiction fun h ↦ quiet (.inr h)⟩
  have same (x:X) (hx:x∈e.target) :
      (rows localMask).1 x = (rows mask).1 x ∧ (rows localMask).2 x = (rows mask).2 x := by
    by_cases live : x∈cover.body a
    · simp only [rows,MixedIntegerWord.withFoldedSource,quarticFoldedSourceRows,
        agree live,and_self]
    · have a₁:=vanish localMask x hx live
      have a₂:=vanish mask x hx live
      exact ⟨a₁.1.trans a₂.1.symm,a₁.2.trans a₂.2.symm⟩
  have re : EqOn (rows localMask).1 (rows mask).1 e.target := fun x hx ↦ (same x hx).1
  have im : EqOn (rows localMask).2 (rows mask).2 e.target := fun x hx ↦ (same x hx).2
  refine ⟨re,im,fun k ↦ ⟨?_,?_⟩⟩
  · intro x hx
    exact ((re.eventuallyEq_of_mem (e.open_target.mem_nhds hx)).iteratedFDeriv ℝ k).eq_of_nhds
  · intro x hx
    exact ((im.eventuallyEq_of_mem (e.open_target.mem_nhds hx)).iteratedFDeriv ℝ k).eq_of_nhds

/-- The colony radius is the physical outer radius, not the fast
wavelength. Both grades are selected before taking a chart. -/
theorem measured_double_window {«ι» : Type*} [Fintype «ι»]
    (J m:ℕ) (degree:m≤J) (V:ℝ) :
    ∃ A B H:ℝ, 0≤A ∧ 0≤B ∧ 0≤H ∧
    ∀ {site:MixedPhysicalSite Key «ι» n M} (mat:FixedGaussianMaterial site)
      (c:X) (r d:Pos) (Ω K : Set X) (amplitude π₀ : M→ℝ),
      mat.body = closedBall c (r:ℝ) → closedBall c (r:ℝ) ⊆ Ω → Ω ⊆ mat.chart.target →
      K ⊆ mat.body → mat.chart.symm '' K ⊆ tsupport amplitude →
      tsupport amplitude ⊆ mat.chart.source ∩ (mat.chart : M→X) ⁻¹' ball c ((r:ℝ)/2) →
      ContMDiff IM 𝓘(ℝ,ℝ) ∞ π₀ → (d:ℝ) ≤ r → (d:ℝ) ≤ 1 → ‖mat.frequency‖ ≤ V →
      let mask := π₀ ∘ (mat.chart.symm:X→M)
      let buffer := closedBall c (r:ℝ)
      let lambda₀ : Pos := ⟨(d:ℝ)^2, pow_pos d.property _⟩
      ∀ (l:Key) (φ:Key→X→ℝ) (wave:Key→ℝ) (L:ℝ),
      φ l = mat.extension.phase ∘ (mat.chart.symm : X→M) →
      wave l=(d:ℝ)^2 → ForcingJet J d Ω buffer mask L →
      ∃ src χ:X→ℝ,
        ContDiff ℝ ∞ src ∧ HasCompactSupport src ∧ tsupport src ⊆ buffer ∧
        EqOn src mask K ∧ ForcingJet J d Ω (tsupport src) src (A*L) ∧
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ buffer ∧
        (∀ z∈tsupport src, χ z = 1) ∧ ForcingJet J r Ω buffer χ B ∧
        ForcingJet m lambda₀ Ω buffer χ B ∧
        ForcingJet m lambda₀ Ω buffer (materialIntegerPhase (Finsupp.single l (2:ℤ)) φ wave) H ∧
        (∀ z∈buffer, φ l =ᶠ[𝓝 z] fun y ↦ mat.frequency (y-mat.center)) := by
  obtain ⟨a,B,ha,hb,buy⟩ := exists_buffered_harmonic_window (n:=n) (M:=M) (ι₁:=«ι») J
  let p := (max 1 (2*V))^J
  have hp : 0 ≤ p := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨(2:ℝ)^J*a,B,‖Complex.ofRealCLM‖*p + (2:ℝ)^J*p*‖Complex.I‖,by positivity,hb,
    by positivity,?_⟩
  intro site mat c r d Ω K amplitude π₀ region inside target small held subordinate smooth
    narrow unit freq mask buffer lambda₀ l φ wave L registered clock cost
  obtain ⟨_,src,χ,ss,cs,_,equal,sc,cc,_,flat,domain,_,_,affine,pay⟩ :=
    buy mat c r Ω K amplitude π₀ region inside small held subordinate smooth
  rw [inter_eq_self_of_subset_left target,region] at pay
  rw [region] at domain affine
  have support : tsupport src ⊆ buffer := by
    intro x hx
    apply domain
    exact subset_tsupport χ (show χ x ≠ 0 by rw [(flat x hx).eq_of_nhds]; exact one_ne_zero)
  have bound := (pay d).2.1 L cost
  rw [max_eq_left ((div_le_one r.property).mpr narrow),one_pow,one_mul] at bound
  have smallWave : (lambda₀:ℝ) ≤ r := by
    change (d:ℝ)^2 ≤ r
    rw [sq]
    exact (mul_le_of_le_one_right d.property.le unit).trans narrow
  have wide := (pay r).1
  rw [div_self r.property.ne', max_self, one_pow, one_mul] at wide
  obtain ⟨gate,_,charge⟩ := pay lambda₀
  rw [max_eq_left ((div_le_one r.property).mpr smallWave),one_pow,one_mul] at gate
  have paid := charge l 2 φ wave (by decide) (by rw [clock]; norm_num [lambda₀]) registered
  have less : (max 1 ‖(2:ℝ) • mat.frequency‖)^J ≤ p := by
    apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left freq (by norm_num))
  have final := paid.increase
    (add_le_add (mul_le_mul_of_nonneg_left less (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left less (by positivity)) (norm_nonneg _)))
  refine ⟨src,χ,ss,cs,support,equal,
    ⟨bound.smooth,bound.budget.1,bound.budget.2.1,fun k hk x hx ↦ bound.budget.2.2 k hk x (support hx)⟩,
    sc,cc,domain,fun _ hx ↦ (flat _ hx).eq_of_nhds,wide,
    ⟨gate.smooth,gate.smooth.of_le (by simp),gate.budget.2.1,
      fun k hk ↦ gate.budget.2.2 k (hk.trans degree)⟩,
    ⟨final.smooth,final.smooth.of_le (by simp),final.budget.2.1,
      fun k hk ↦ final.budget.2.2 k (hk.trans degree)⟩,?_⟩
  intro z hz
  rw [registered]
  exact affine z hz

#print axioms measured_folded_mask_read
#print axioms measured_double_window
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
