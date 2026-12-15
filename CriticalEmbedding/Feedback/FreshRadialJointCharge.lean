import CriticalEmbedding.Convergence.PhysicalSelectedPrimaryRows
import CriticalEmbedding.Feedback.FreshRadialNativeStress

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open Correction.IntegerCarriers Convergence.FreshRegister PrimaryGaussianTransport

private theorem joint_mass_sum_bound {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (mass : J → ℝ) (gram : J → V) {A B : ℝ} (hB : 0 ≤ B)
    (nn : ∀ i, 0 ≤ mass i) (spent : ∑ i, mass i ≤ A) (price : ∀ i, ‖gram i‖ ≤ B) :
    ‖∑ i, mass i • gram i‖ ≤ A*B := by
  refine (norm_sum_le Finset.univ (fun i => mass i • gram i)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right spent hB)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nn i)]
  exact mul_le_mul_of_nonneg_left (price i) (nn i)

/-- The same angular budget used by the quadratic observable pays the
linear first variation. Its cost is a square root, including for repeated
addresses and labels of zero intensity. -/
theorem freshRadial_root_mass {Θ J : Type*} [Fintype J] {jac α a loss I₀ : ℝ}
    (intensity : Θ → ℝ) (pick : J → Θ) (weight fee : J → ℝ)
    (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ i, 0 ≤ weight i)
    (ap : 0 < a) (small : a ≤ 1) (allowed : loss ≤ 1/40)
    (total : (∑ i, |weight i * (jac * intensity (pick i))|) ≤ a^(-loss)*I₀)
    (cap : J → ℝ) (bound : ∀ i, fee i ≤ cap i*a^(1/8+1/40:ℝ)) :
    (∑ i, |Real.sqrt (weight i)*Real.sqrt (jac*(α^2*intensity (pick i)))| * fee i) ≤
      Real.sqrt (∑ i, (cap i)^2) * |α| * Real.sqrt I₀ * a^(1/8+1/80:ℝ) := by
  let b (i : J) := |Real.sqrt (weight i)*Real.sqrt (jac*(α^2*intensity (pick i)))|
  have nn : 0 ≤ I₀ := by
    by_contra! bad
    exact (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ap (-loss)) bad).not_ge
      ((Finset.sum_nonneg (fun i _ => abs_nonneg _)).trans total)
  have quadratic : ∑ i, b i ^ 2 ≤ α^2 * (a^(-loss)*I₀) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left total (sq_nonneg α))
    rw [Finset.mul_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [b]
    rw [sq_abs,mul_pow,Real.sq_sqrt (hw i),
      Real.sq_sqrt (mul_nonneg hj (mul_nonneg (sq_nonneg _) (hi _))),
      abs_of_nonneg (mul_nonneg (hw i) (mul_nonneg hj (hi _)))]
    ring
  have paid : 0 ≤ ∑ i, (cap i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have cauchy : (∑ i, b i * cap i)^2 ≤ (∑ i, (cap i)^2) * ∑ i, b i^2 := by
    have pair (i : J) :
        2*(b i*cap i)*(∑ j, b j*cap j) ≤ (cap i)^2 * (∑ j, b j^2) + b i^2 * (∑ j, (cap j)^2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (b j*cap i - b i*cap j)])
    have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pair i)
    rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,
      ← Finset.sum_mul] at all
    linarith only [all]
  let P := Real.sqrt (∑ i, (cap i)^2) * |α| * Real.sqrt I₀
  have hp : 0 ≤ P := by dsimp only [P]; positivity
  have linear : (∑ i, b i * cap i) ≤ P * a^(-loss/2) := by
    have lhs := cauchy.trans (mul_le_mul_of_nonneg_left quadratic paid)
    have rhs : (P * a^(-loss/2))^2 = (∑ i, (cap i)^2)*(α^2*(a^(-loss)*I₀)) := by
      dsimp only [P]
      rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt paid,sq_abs,Real.sq_sqrt nn,
        ← Real.rpow_natCast (a^(-loss/2)),← Real.rpow_mul ap.le]
      rw [show -loss/2 * ((2:ℕ):ℝ) = -loss by push_cast; ring]
      ring
    exact le_of_sq_le_sq (lhs.trans_eq rhs.symm) (by positivity)
  calc
    _ ≤ ∑ i, b i * (cap i * a^(1/8+1/40:ℝ)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _))
    _ = (∑ i, b i * cap i) * a^(1/8+1/40:ℝ) := by rw [Finset.sum_mul]; simp only [mul_assoc]
    _ ≤ (P * a^(-loss/2)) * a^(1/8+1/40:ℝ) :=
      mul_le_mul_of_nonneg_right linear (by positivity)
    _ = P * a^(-loss/2+(1/8+1/40):ℝ) := by
      rw [Real.rpow_add ap (-loss/2) (1/8+1/40:ℝ),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ap small (by linarith only [allowed])) hp


/-- Evaluate the same mounted position three ways. The pair in the
last identity is the complete local *quadratic* reading: the original
Gram table in the selected chart and the physical doubled row, with a
single real mass outside both. Its companion first variation pays only
the root of the common budget and the Euclidean cost of the active rows. -/
theorem freshRadial_joint_charge {Θ J : Type*} [Fintype J]
    (Z : Θ → FixedGaussianMaterial site) (jac α : ℝ)
    (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ)
    (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ i, 0 ≤ weight i)
    {loss I₀ : ℝ} (allowed : loss ≤ 1/40)
    (total : (∑ i, |weight i * (jac * intensity (pick i))|) ≤ site.amplitude^(-loss)*I₀)
    {S F : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (named : ∀ l, U.label l = Finsupp.single (.inl l.val) 1)
    (slot : J → Fin U.weight.count)
    («D» : J → MixedIntegerWord (ℕ ⊕ ℕ) L S F n q)
    (dbl : ∀ i, («D» i).label = Finsupp.single (.inl (slot i).val) 2)
    (mask : J → X → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (site.chart («D» i).source).target)
    (chart : OpenPartialHomeomorph M X)
    (source : ∀ i, (Z (pick i)).chart = chart)
    (observed : ∀ i, site.chart («D» i).source = chart)
    (G : X → Y) {O : Set X} (op : IsOpen O) (inc : O ⊆ chart.target)
    (reg : ∀ z ∈ O, DifferentiableAt ℝ G z) {x : X} (hx : x ∈ O)
    (m : ℕ) (v : Pos) (gain : ℝ) (u w : X)
    (fee cap : J → ℝ)
    (bound : ∀ i, fee i ≤ cap i*site.amplitude^(1/8+1/40:ℝ)) :
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    let mass := fun i => weight i*(jac*(α^2*intensity (pick i)))
    let carrier := fun (side : Bool) i => if side then (Z (pick i)).nativeImag else (Z (pick i)).nativeReal
    let position := fun (side : Bool) i => if side then V.imagPosition i else V.realPosition i
    let word := fun i => («D» i).withFoldedSource j site U U U 0 (mask i)
    let phase := fun i => materialIntegerPhase (Finsupp.single (.inl (slot i).val : ℕ ⊕ ℕ) 1)
      (site.phase («D» i).source) (site.wavelength («D» i).source)
    let symbol := fun i y => recoveredPair (phase i y)
      (fderiv ℝ (Z (pick i)).nativeReal y) (fderiv ℝ (Z (pick i)).nativeImag y)
    let readout := fun i y (s : S) =>
      (V.chartMean chart i y, (((word i).forcing.1 y s:ℂ)+Complex.I*((word i).forcing.2 y s:ℂ))/2)
    let gram := fun i y (s : S) =>
      ((FixedGaussianMaterial.family Z).chartMean chart (pick i) y,
        (mask i y:ℂ)*squareStress j (symbol i y) s/2)
    (∀ i, U.weight.realField (slot i) = V.realPosition i) →
    (∀ i, U.weight.imagField (slot i) = V.imagPosition i) →
    (∀ side i, ForcingJet m v O {x} (gain • primaryMetricVariation G (carrier side i) u w) (fee i)) →
    (∀ side, ForcingJet m v O {x}
      (gain • primaryMetricVariation G (fun y => ∑ i, position side i (chart.symm y)) u w)
      (Real.sqrt (∑ i, (cap i)^2)*|α| * Real.sqrt I₀*site.amplitude^(1/8+1/80:ℝ))) ∧
    (∀ i y s, readout i y s = mass i • gram i y s) ∧
    (∀ y s, ∑ i, readout i y s = ∑ i, mass i • gram i y s) ∧
    (∀ y s (B : ℝ), 0 ≤ B → (∀ i, ‖gram i y s‖ ≤ B) →
      ‖∑ i, readout i y s‖ ≤ α^2 * (site.amplitude^(-loss)*I₀) * B) := by
  intro V mass carrier position word phase symbol readout gram re im jets
  have exactPair (i : J) (y : X) (s : S) : readout i y s = mass i • gram i y s := by
    have joint := selected_primary_joint Z jac α intensity pick weight i hj hi hw j site U named
      (slot i) («D» i) (dbl i) (mask i) (inside i) y s (re i) (im i) ((observed i).trans (source i).symm)
    have first := joint.1
    rw [observed i] at first
    apply Prod.ext
    · exact first
    · change (((word i).forcing.1 y s:ℂ)+Complex.I*((word i).forcing.2 y s:ℂ))/2 =
        mass i • ((mask i y:ℂ)*squareStress j (symbol i y) s/2)
      rw [Complex.real_smul]
      exact joint.2
  have all (y : X) (s : S) : ∑ i, readout i y s = ∑ i, mass i • gram i y s :=
    Finset.sum_congr rfl (fun i _ => exactPair i y s)
  refine ⟨?_,exactPair,all,?_⟩
  · intro side
    have first := freshRadial_installed_strain Z jac α intensity pick weight chart source G op inc
      reg hx m v gain u w side fee (selected_primary_positions Z jac α intensity pick weight) (jets side)
    exact first.increase (freshRadial_root_mass (α:=α) intensity pick weight fee hj hi hw
      site.positive site.small allowed total cap bound)
  · intro y s B hB price
    have nn (i : J) : 0 ≤ mass i := mul_nonneg (hw i) (mul_nonneg hj (mul_nonneg (sq_nonneg _) (hi _)))
    have spent : ∑ i, mass i ≤ α^2 * (site.amplitude^(-loss)*I₀) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left total (sq_nonneg α))
      rw [Finset.mul_sum]
      apply le_of_eq
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [abs_of_nonneg (mul_nonneg (hw i) (mul_nonneg hj (hi _)))]
      dsimp only [mass]; ring
    rw [all y s]
    exact joint_mass_sum_bound mass (fun i => gram i y s) hB nn spent price

#print axioms freshRadial_root_mass
#print axioms freshRadial_joint_charge
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
