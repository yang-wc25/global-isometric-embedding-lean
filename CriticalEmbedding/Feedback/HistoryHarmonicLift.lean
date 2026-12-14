import CriticalEmbedding.Feedback.SlowResidual

/-! # Lifting a forced slow harmonic at the actual divided geometry

The scalar costs for the tangent and normal terms need not agree.
The tangential inverse uses the divided chart and the slope. The
normal inverse uses the original stress row and the unaltered metric.
-/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation
open Installation.FirstJetClass CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open SignedPencils.P04 GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

def historyHarmonicLiftFactor (dim J : ℕ) (cG G₀ row invoice C H : ℝ) : ℝ :=
  let T := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 row) invoice
  |(2:ℝ)^J*T*C + (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*H*R))|

theorem history_harmonic_lift
    {L κ : Type*} [Fintype L] [DecidableEq κ] {dim J ord : ℕ}
    {site : MixedPhysicalSite κ L n M} {o : L}
    (N : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ p : S, p ≠ 0 → 0 < met p p)
    {Ω Z O window : Set X} {v : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ row invoice C H charge : ℝ}
    (geo : PhysicalSourceRowGeometry N.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen O) (inside : O ⊆ Ω) (sample : O ⊆ Z)
    (dom : O ⊆ N.domain) (room : O ⊆ window) (order : J+1 ≤ ord)
    (narrow : (v:ℝ) ≤ ℓ) (fit : ℓ ≤ 2*τ) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N met ord window τ row invoice)
    (nn : 0 ≤ charge) (u : X → X) (residual : X → StrongDual ℝ S)
    (field : ForcingJet J v O O u (C*charge))
    (stress : ForcingJet J v O O residual (H*charge)) :
    ForcingJet J v O O
      (registeredHarmonicSynthesis N.stress met site.σ
        (site.reference ∘ ((site.chart o).symm : X → M)) N.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) u residual)
      (historyHarmonicLiftFactor dim J cG G₀ row invoice C H*charge) := by
  let F := site.reference ∘ ((site.chart o).symm : X → M)
  let G := site.G ∘ ((site.chart o).symm : X → M)
  let a := (site.scale:ℝ)
  let P := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 row) invoice
  have nz : a ≠ 0 := site.scale.property.ne'
  have same : F = a • G := funext fun x => (smul_inv_smul₀ nz (F x)).symm
  have wp := v.2.trans_le narrow
  have geom := registered_slot_geometry geo inside sample order wp v
  have one : (max 1 ((v:ℝ)/ℓ))^(J+1) = 1 := by
    rw [max_eq_left ((div_le_one wp).mpr narrow),one_pow]
  simp only [one,one_mul,abs_of_nonneg hg] at geom
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) O := geom.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨smooth,paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) O O op Subset.rfl reg geom.immersion J v cG G₀ v.2 cg hg geom.gram
    (fun k hk x hx => by
      rw [norm_iteratedFDeriv_fderiv]
      exact geom.position k (hk.trans (Nat.le_succ _)) x hx)
  have pn : 0 ≤ P := mul_nonneg (mul_nonneg (by positivity) hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr cg.le) (by positivity) J)
  have lift : ForcingJet J v O O (fun x => freeGramRightInverse (fderiv ℝ G x)) P :=
    ⟨smooth,smooth.of_le (by simp),pn,paid⟩
  have scaled := (ForcingJet.scale op Subset.rfl site.slope field).increase
    (mul_le_of_le_one_left field.budget.2.1 site.slope_le)
  have tangent := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (X →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le lift scaled
  have normal := registered_fine_position_normal N met op dom room (narrow.trans fit)
    ((Nat.le_succ J).trans order) rows positive _ stress
  have total := ForcingJet.add op Subset.rfl tangent normal
  let coeff := (2:ℝ)^J*P*C + (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*H*R))
  have cost : (2:ℝ)^J*P*(C*charge) +
      (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*(H*charge)*R)) ≤ |coeff|*charge := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_abs_self coeff) nn)
    unfold coeff
    ring
  refine ForcingJet.congr op Subset.rfl (total.increase cost) ?_
  intro x hx
  have sf : ContDiffOn ℝ ∞ F O := by rw [same]; exact geom.smooth.const_smul a
  have shape := normalChart_physical_shape N x (dom hx) (sf.contDiffAt (op.mem_nhds hx))
  have first : fderiv ℝ F x = a • fderiv ℝ G x := by rw [same,fderiv_const_smul_field] <;> rfl
  have scaledLift : freeGramRightInverse (fderiv ℝ F x) (site.σ • u x) =
      freeGramRightInverse (fderiv ℝ G x) (site.slope • u x) := by
    change freeGramRightInverse (fderiv ℝ F x) ((a*site.slope) • u x) = _
    rw [first,← smul_smul,map_smul,registered_offset_lift_scale _ (geom.immersion x hx) a nz]
  change freeGramRightInverse (fderiv ℝ F x) (site.σ • u x) +
    N.frame x (registeredRiesz dim (metricRowCoefficient met
      (physicalMaterialShapeRow N.stress site.σ F N.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) x)
      (residual x))) = _
  rw [← shape,scaledLift]
  all_goals rfl

#print axioms historyHarmonicLiftFactor
#print axioms history_harmonic_lift

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
