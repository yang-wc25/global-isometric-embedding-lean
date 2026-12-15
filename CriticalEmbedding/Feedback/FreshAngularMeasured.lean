import CriticalEmbedding.Feedback.FreshPhysicalMeasured
import CriticalEmbedding.Feedback.FreshAngularShell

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

variable {σ Θ Ξ : Type*} [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {coordinates : Θ → σ → ℝ} {N : ℕ}

local notation "Vₐ" => EuclideanSpace ℝ σ

/-- A dead radial cell may use any dummy field. This computation needs
neither a positive multiplier nor a live carrier on that cell. -/
private theorem fresh_dead_mean {site : Site} {I : Type*} (src : Ξ → FixedGaussianMaterial site)
    (pick : I → Ξ) (W : I → ℝ) (jac : ℝ) (bill : Ξ → ℝ) (hw : ∀ j, 0 ≤ W j)
    (i : «ι») (j : I) (x : X₀) :
    let G := FixedGaussianMaterial.family src
    let V := G.reweight (fun θ => jac * ((0:ℝ)^2 * bill θ))
    ((V.select pick).reweight W).chartMean (site.chart i) j x = 0 := by
  intro G V
  let ob := site.chart i
  have R : ((V.select pick).reweight W).chartMean ob j x =
      W j • V.chartMean ob (pick j) x :=
    (V.select (fun _ : Icc (0:ℝ) 1 => pick j)).chartMean_reweight
      (fun _ => W j) (fun _ => hw j) ob ⟨0,le_rfl,zero_le_one⟩ x
  have H : V.chartMean ob (pick j) x =
      (jac * ((0:ℝ)^2 * bill (pick j))) • G.chartMean ob (pick j) x :=
    (G.select (fun _ : Icc (0:ℝ) 1 => pick j)).chartMean_reweight
      (fun _ => jac * ((0:ℝ)^2 * bill (pick j))) (fun _ => by simp)
      ob ⟨0,le_rfl,zero_le_one⟩ x
  rw [H] at R
  change ((V.select pick).reweight W).chartMean ob j x = _
  rw [R]
  ext u v
  change W j * ((jac * ((0:ℝ)^2 * bill (pick j))) * (G.chartMean ob (pick j) x u v)) = 0
  ring

/-- Full positive-width quadrature for the true selected physical rows.
A single density `weight` on the material family is used on the original
angular law and on the entire finite table. Its angular derivatives are
included; the frozen central mask and the Jacobian remain outside. -/
theorem fresh_angular_measured (basis : Basis τ ℝ S) (j₀ : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (m p «D» : ℕ) (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω) (sf : ∀ f∈fs,SmoothColumnOn Ω f) (a l : I₀) :
    let E := ratioReceiverEnergy basis j₀ μ G frame strength H ξ fs b weight «D» a l
    ∃ c>0,∃ C>0, ∀ (Q : PositiveMomentRule ν
       (polynomialMoments (polynomialMomentExponent p) coordinates) N),
      Continuous coordinates →
      ∀ (U : Vₐ →L[ℝ] Z) (anchor : Z) (r size : ℝ), 0 ≤ r →
      (∀ θ, ‖angularVector coordinates θ‖ ≤ size) →
      (∀ θ, ∀ t ∈ Icc (0:ℝ) 1, anchor+U (t • (r • angularVector coordinates θ)) ∈ K) →
      let pts := fun θ => anchor + U (r • angularVector coordinates θ)
      ∀ (site : Site) (i : «ι») (χ η : X₀ → ℝ) (ρ : ℝ) (z Y : X₀),
      ‖ρ • Y‖ < 1 → (∀ y : X₀, ‖y‖<1 → χ y=1) →
      ∀ (h b₀ : ℝ) (hh : 0<h), h≤1 → ∀ hb : 0<b₀, b₀≤1 →
      let d := h*b₀
      let w := (⟨d,mul_pos hh hb⟩ : Pos₀)
      let x := z + d • Y
      x ∈ L → x ∈ (site.chart i).target →
      ∀ (src : Ξ → FixedGaussianMaterial site) (address : Θ ≃ Ξ)
        (mass jac β : ℝ) (bill : Ξ → ℝ),
      0 ≤ mass → 0 ≤ jac → (∀ θ, 0 ≤ bill θ) →
      let pick := address ∘ Q.node
      let W := fun j => mass * Q.weight j
      (β≠0 → ∀ j, let v := pts (Q.node j)
        ∃ hv : v ∈ Ω, b v = b₀ ∧ weight v = bill (pick j) ∧
        ∃ vs : List Col₀, fs.map (fun f => f v) = normalizeHistory (b₀:ℂ) vs ∧
        (∀ u : Fin vs.length,∀ t,(vs.get u t).totalDegree≤«D») ∧
        ∃ B : PositiveForwardMaterial site i j₀ μ G frame strength (H v)
          (symm v hv) (pos v hv) (ξ v) vs χ η ρ z w, src (pick j) = B.placed) →
      let P := (((FixedGaussianMaterial.family src).reweight
        (fun θ => jac * (β^2 * bill θ))).select pick).reweight W
      ∀ k₀ ≤ m,
        let readout := fun θ => (iteratedFDeriv ℝ k₀ E (((h,pts θ),x),Y)
          ).compContinuousLinearMap (fun _ => freshOffsetTangent d)
        ‖(∑ j, iteratedFDeriv ℝ k₀ (fun v : X₀ =>
            P.chartMean (site.chart i) j (z+d • v) (e₀ a) (e₀ l)) Y) -
          (mass*jac*β^2) • ∫ θ, readout θ ∂ν‖ ≤
          (mass*jac*β^2)*(2*(C*Real.exp (-c*‖Y‖^2)*(‖U‖*(r*size))^(p+1)/(p.factorial:ℝ))) := by
  intro E
  obtain ⟨K₀,compact,inside,sub⟩ := exists_compact_between ck opΩ ko
  obtain ⟨c,cp,C,cc,all⟩ := fresh_marked_receiver_jet basis j₀ μ α G frame strength H ξ fs b weight
    (p+1+m) «D» Ω O opΩ op K₀ L compact cl sub lo phys imm hf ht normal sH sξ symm pos sb sw sf a l
  refine ⟨c,cp,C,cc,?_⟩
  intro Q hc U anchor r size rp hsize track pts site i χ η ρ z Y hit one h b₀ hh h1 hb b1 d w x
    lx target src address mass jac β bill hm hj nn pick W owns P k₀ hk readout
  have hd : 0<d := mul_pos hh hb
  have small : d ≤ 1 := mul_le_one₀ h1 hb.le b1
  have hw (j : Fin N) : 0 ≤ W j := mul_nonneg hm (Q.positive j).le
  have price := fresh_observed_angular Q hc E k₀ (interior K₀) isOpen_interior anchor U h d hd.le
    small x Y r size (C*Real.exp (-c*‖Y‖^2)) rp (by positivity) hsize
    (fun v hv => (all v (interior_subset hv) x lx h ⟨hh.le,h1⟩ Y).1) (by
      intro θ t ht
      have good := inside (track θ t ht)
      exact ⟨good,(all _ (interior_subset good) x lx h ⟨hh.le,h1⟩ Y).2 _
        (Nat.add_le_add_left hk _)⟩)
  have eq (j : Fin N) : iteratedFDeriv ℝ k₀ (fun v : X₀ =>
      P.chartMean (site.chart i) j (z+d • v) (e₀ a) (e₀ l)) Y =
      (mass*jac*β^2) • Q.weight j • readout (Q.node j) := by
    by_cases dead : β = 0
    · have zero (y : X₀) : P.chartMean (site.chart i) j y = 0 := by
        unfold P
        rw [dead]
        exact fresh_dead_mean src pick W jac bill hw i j y
      simp [zero,dead]
    obtain ⟨hv,hb₀,hbill,vs,same,deg,B,placed⟩ := owns dead j
    let v := pts (Q.node j)
    have gate : ∀ᶠ u in 𝓝 Y, z+d • u ∈ (site.chart i).target :=
      (show Continuous (fun u : X₀ => z+d • u) by fun_prop).continuousAt
        ((site.chart i).open_target.mem_nhds target)
    have nearby : ∀ᶠ u in 𝓝 Y, z+d • u ∈ O :=
      (show Continuous (fun u : X₀ => z+d • u) by fun_prop).continuousAt (op.mem_nhds (lo lx))
    have disk : ∀ᶠ u in 𝓝 Y, ‖ρ • u‖ < 1 :=
      (show Continuous (fun u : X₀ => ‖ρ • u‖) by fun_prop).continuousAt (Iio_mem_nhds hit)
    have chart : (src (pick j)).chart = site.chart i := by
      rw [placed]
      exact congrArg site.chart B.source
    let f := fun u : X₀ => E (((h,v),z+d • u),u)
    have germ : (fun u : X₀ => P.chartMean (site.chart i) j (z+d • u) (e₀ a) (e₀ l))
        =ᶠ[𝓝 Y] ((mass*jac*β^2)*Q.weight j) • f := by
      filter_upwards [nearby,disk,gate] with u hu hρ gu
      let y := z+d • u
      have row := fresh_selected_pair src pick W jac β bill hw hj nn j y
        (by rw [chart]; exact gu) (e₀ a) (e₀ l)
      dsimp only at row
      rw [chart,placed] at row
      have off : primaryOffset z d y = u := by simp [primaryOffset,y,smul_smul,hd.ne']
      have actualB : b v = b₀ := hb₀
      have actualW : weight v = bill (pick j) := hbill
      have same' : fs.map (fun f => f v) = normalizeHistory (b v:ℂ) vs := by rw [actualB]; exact same
      have herm := same_material_receiver_hermitian basis j₀ μ α G frame strength H ξ fs b weight «D» Ω O opΩ op
        phys imm hf ht normal sH sξ symm pos sb sf v hv z y hu h hh (actualB.symm ▸ hb) vs same' deg a l
      dsimp only at herm
      change E (((h,v),y),primaryOffset z (h*b v) y)=_ at herm
      rw [actualB] at herm
      change E (((h,v),y),primaryOffset z d y)=_ at herm
      rw [off] at herm
      have innerEq := B.inner_hermitian y (e₀ a) (e₀ l) (by
        change ‖ρ • primaryOffset z d y‖ < 1
        rw [off]
        exact hρ) one
      have read : E (((h,v),y),u) = bill (pick j) * ((1/2:ℝ) *
          (inner ℝ (fderiv ℝ B.placed.nativeReal y (e₀ a)) (fderiv ℝ B.placed.nativeReal y (e₀ l)) +
          inner ℝ (fderiv ℝ B.placed.nativeImag y (e₀ a)) (fderiv ℝ B.placed.nativeImag y (e₀ l)))) := by
        rw [←actualW]
        exact herm.trans (congrArg (fun t : ℝ => weight v*t) innerEq.symm)
      change P.chartMean (site.chart i) j y (e₀ a) (e₀ l) =
        ((mass*jac*β^2)*Q.weight j)*E (((h,v),y),u)
      rw [row,read]
      unfold W
      ring
    have hp : v ∈ K := by simpa only [one_smul] using track (Q.node j) 1 ⟨zero_le_one,le_rfl⟩
    have reg : ContDiffAt ℝ ∞ E (((h,v),z+d • Y),Y) :=
      (all v (interior_subset (inside hp)) x lx h ⟨hh.le,h1⟩ Y).1
    have sf₀ : ContDiffAt ℝ k₀ f Y :=
      (reg.comp (f := fun u : X₀ => (((h,v),z+d • u),u)) Y (by fun_prop)).of_le (by simp)
    rw [(germ.iteratedFDeriv ℝ k₀).eq_of_nhds, iteratedFDeriv_const_smul_apply sf₀,smul_smul]
    exact congrArg (fun g : X₀ [×k₀]→L[ℝ] ℝ => ((mass*jac*β^2)*Q.weight j) • g)
      (fresh_track_affine E v z Y h d k₀ reg)
  simp only [eq]
  rw [←Finset.smul_sum,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (mul_nonneg hm hj) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left price (mul_nonneg (mul_nonneg hm hj) (sq_nonneg β))

end PlacedComparison
#print axioms fresh_angular_measured
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
