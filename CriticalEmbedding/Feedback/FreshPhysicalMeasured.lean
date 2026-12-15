import CriticalEmbedding.Feedback.FreshPhysicalTaylor
import CriticalEmbedding.Feedback.FreshGramMeasured

noncomputable section
open Module (Basis)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Matrix MvPolynomial Manifold Bundle
open IsManifold Function
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Matrix MatrixOrder ComplexOrder ComplexConjugate Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Endpoint.GaussianPrimary
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3200000

variable {n : ℕ}
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "coord" => EuclideanSpace.equiv I₀ ℝ
local notation "Pos₀" => {d : ℝ // 0<d}


section PlacedComparison

variable {Z S τ M «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»] {k : ℕ}
local notation "N₀" => E k
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "P₀" => (ℝ × Z) × X₀

theorem fresh_material_chart_pair {site : Site} {Θ : Type*} (src : Θ → FixedGaussianMaterial site)
    (k : Θ) (x : X₀) (target : x ∈ (src k).chart.target) (u v : X₀) :
    (FixedGaussianMaterial.family src).chartMean (src k).chart k x u v =
      (1/2:ℝ)*(
        inner ℝ (fderiv ℝ (src k).nativeReal x u) (fderiv ℝ (src k).nativeReal x v)+
        inner ℝ (fderiv ℝ (src k).nativeImag x u) (fderiv ℝ (src k).nativeImag x v)) := by
  let T := src k
  have atlas : T.chart ∈ IsManifold.maximalAtlas 𝓘(ℝ,X₀) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart T.source) _ _
  let R := T.onManifold T.nativeReal
  let I := T.onManifold T.nativeImag
  change (1/2:ℝ)*(inner ℝ (weightChartVelocity T.chart R x u)
    (weightChartVelocity T.chart R x v) + inner ℝ (weightChartVelocity T.chart I x u)
    (weightChartVelocity T.chart I x v)) = _
  have re (p : X₀) : weightChartVelocity T.chart R x p = fderiv ℝ T.nativeReal x p := by
    unfold weightChartVelocity
    erw [←fderiv_chart_repr_apply R T.chart atlas target
      (T.real_spec.1.contMDiffAt.mdifferentiableAt (by simp)) p,(T.real_spec.2.2 x target).fderiv_eq (𝕜:=ℝ)]
  have im (p : X₀) : weightChartVelocity T.chart I x p = fderiv ℝ T.nativeImag x p := by
    unfold weightChartVelocity
    erw [←fderiv_chart_repr_apply I T.chart atlas target
      (T.imag_spec.1.contMDiffAt.mdifferentiableAt (by simp)) p,(T.imag_spec.2.2 x target).fderiv_eq (𝕜:=ℝ)]
  rw [re,re,im,im]


/-- The true two-stage physical read at one address, with exactly
one copy of each mass and the cutoff coefficient squared only once. -/
theorem fresh_selected_pair {site : Site} {Θ I : Type*} (src : Θ → FixedGaussianMaterial site)
    (pick : I → Θ) (W : I → ℝ) (jac β : ℝ) (bill : Θ → ℝ)
    (hw : ∀ i, 0 ≤ W i) (hj : 0 ≤ jac) (hb : ∀ θ, 0 ≤ bill θ)
    (i : I) (x : X₀) (target : x ∈ (src (pick i)).chart.target) (u v : X₀) :
    let G := FixedGaussianMaterial.family src
    let V := G.reweight (fun θ => jac * (β^2 * bill θ))
    let P := (V.select pick).reweight W
    let T := src (pick i)
    P.chartMean T.chart i x u v =
      (W i * (jac * (β^2 * bill (pick i)))) *
        ((1/2:ℝ)*(inner ℝ (fderiv ℝ T.nativeReal x u) (fderiv ℝ T.nativeReal x v)+
          inner ℝ (fderiv ℝ T.nativeImag x u) (fderiv ℝ T.nativeImag x v))) := by
  intro G V P T
  have row : P.chartMean T.chart i x =
      W i • V.chartMean T.chart (pick i) x :=
    (V.select (fun _ : Icc (0:ℝ) 1 => pick i)).chartMean_reweight
      (fun _ => W i) (fun _ => hw i) T.chart ⟨0,le_rfl,zero_le_one⟩ x
  have gain : V.chartMean T.chart (pick i) x =
      (jac * (β^2 * bill (pick i))) • G.chartMean T.chart (pick i) x :=
    (G.select (fun _ : Icc (0:ℝ) 1 => pick i)).chartMean_reweight
      (fun _ => jac * (β^2 * bill (pick i)))
      (fun _ => mul_nonneg hj (mul_nonneg (sq_nonneg β) (hb (pick i))))
      T.chart ⟨0,le_rfl,zero_le_one⟩ x
  rw [row,gain,smul_smul]
  exact congrArg (fun t : ℝ => W i * (jac*(β^2*bill (pick i))) * t)
    (fresh_material_chart_pair src (pick i) x target u v)

/-- Same finite selected physical slots, not a separate proxy quadrature.
`mass` is the original Haar volume and `bill` is the jointly repaired
density. The right side only depends on their paid weighted sum. -/
theorem fresh_width_measured (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b : Z → ℝ)
    (m q «D» : ℕ) (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sf : ∀ f∈fs,SmoothColumnOn Ω f) (a l : I₀) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b (fun _ => 1) «D» a l
    ∃ c>0, ∃ C≥0, ∀ (site : Site) (i : «ι») (χ η : X₀ → ℝ) (ρ : ℝ)
      (z Y : X₀), ‖ρ • Y‖<1 → (∀ y : X₀, ‖y‖<1 → χ y=1) →
      ∀ h : ℝ, ∀ hh : 0<h, h≤1 →
      ∀ {Θ I : Type*} [Fintype I] (src : Θ → FixedGaussianMaterial site)
        (pick : I → Θ) (W : I → ℝ) (jac β : ℝ) (bill : Θ → ℝ),
      (∀ i, 0 ≤ W i) → 0 ≤ jac → (∀ θ, 0 ≤ bill θ) →
      ∀ (p : I → Z) (hp : ∀ r, p r ∈ K)
        (hb : ∀ r, 0 < b (p r)), (∀ r, b (p r) ≤ 1) →
      let d := fun r => h * b (p r)
      let w := fun r => (⟨d r,mul_pos hh (hb r)⟩ : Pos₀)
      (∀ r,∀ t∈Icc (0:ℝ) 1,z+t • (d r • Y)∈L) →
      (∀ r,z+d r • Y ∈ (site.chart i).target) →
      (∀ r,∃ vs : List Col₀,fs.map (fun f => f (p r))=normalizeHistory (b (p r):ℂ) vs ∧
        (∀ u : Fin vs.length,∀ t,(vs.get u t).totalDegree≤«D») ∧
        ∃ B : PositiveForwardMaterial site i j μ G frame strength (H (p r))
          (symm (p r) (ko (hp r))) (pos (p r) (ko (hp r))) (ξ (p r)) vs χ η ρ z (w r),
          src (pick r) = B.placed) →
      let P := (((FixedGaussianMaterial.family src).reweight
        (fun θ => jac * (β^2 * bill θ))).select pick).reweight W
      let coeff := fun r => W r * (jac * (β^2 * bill (pick r)))
      ∀ k₀ ≤ m,
        let Taylor := fun r =>
          (frechetTaylor (iteratedFDeriv ℝ k₀ E) q ((((0,p r),z):(ℝ × Z) × X₀),Y)
            (h • (((1,0),b (p r) • Y),0))).compContinuousLinearMap (fun _ => freshOffsetTangent (d r))
        ‖(∑ r, iteratedFDeriv ℝ k₀ (fun v : X₀ =>
              P.chartMean (site.chart i) r (z+d r • v) (e₀ a) (e₀ l)) Y)
          - ∑ r, coeff r • Taylor r‖ ≤
          (∑ r, coeff r) * (C*h^(q+1)*Real.exp (-c*‖Y‖^2)) := by
  intro E
  obtain ⟨c,cp,C,cn,control⟩ := fresh_placed_width_jets (M:=M) («ι»:=«ι»)
    basis j μ α G frame strength H ξ fs b (fun _ => 1)
    m q «D» K Ω L O ck cl opΩ op ko lo phys imm hf ht normal sH sξ symm pos sb contDiffOn_const sf a l
  refine ⟨c,cp,C,cn,?_⟩
  intro site i χ η ρ z Y innerY unit h hh h1 Θ I inst src pick W jac β bill hw hj hb p hp bp b1
    d w track target realize P coeff k₀ hk Taylor
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro r _
  obtain ⟨vs,eq,deg,B,same⟩ := realize r
  have paid := control (p r) (hp r) z Y h hh h1 (bp r) (b1 r) (track r) vs eq deg
    site i χ η ρ innerY unit B
  let pair := fun v : X₀ =>
    let u := z + d r • v
    (1:ℝ) * ((1/2:ℝ) * (
      inner ℝ (fderiv ℝ B.placed.nativeReal u (e₀ a)) (fderiv ℝ B.placed.nativeReal u (e₀ l)) +
      inner ℝ (fderiv ℝ B.placed.nativeImag u (e₀ a)) (fderiv ℝ B.placed.nativeImag u (e₀ l))))
  have nn : 0 ≤ coeff r := mul_nonneg (hw _) (mul_nonneg hj (mul_nonneg (sq_nonneg _) (hb _)))
  have eqChart : (src (pick r)).chart = site.chart i := by
    rw [same]
    exact congrArg site.chart B.source
  have gate : ∀ᶠ v in 𝓝 Y,z+d r • v ∈ (site.chart i).target :=
    (show Continuous (fun v : X₀ => z+d r • v) by fun_prop).continuousAt
      ((site.chart i).open_target.mem_nhds (target r))
  have germ : (fun v : X₀ => P.chartMean (site.chart i) r (z+d r • v) (e₀ a) (e₀ l))
      =ᶠ[𝓝 Y] coeff r • pair := by
    filter_upwards [gate] with v hv
    have row := fresh_selected_pair src pick W jac β bill hw hj hb r (z+d r • v)
      (by rw [eqChart]; exact hv) (e₀ a) (e₀ l)
    dsimp only at row
    rw [eqChart,same] at row
    simpa only [Pi.smul_apply,smul_eq_mul,one_mul,pair,P,coeff] using row
  have reg : ContDiffAt ℝ k₀ pair Y := paid.1.of_le (by simp)
  rw [(germ.iteratedFDeriv ℝ k₀).eq_of_nhds,iteratedFDeriv_const_smul_apply reg,←smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left (paid.2 k₀ hk) nn

end PlacedComparison
#print axioms fresh_width_measured
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
