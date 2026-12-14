import CriticalEmbedding.Feedback.HistoryNormalJets

/-! Recover the original triangular moment operator after integrating the
actual diagonal error. The open observation ball supplies smoothness.
Only points of the closed support are charged, using the same v as in
the original signed coefficients. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

namespace SpatialGaussianFamily

/-- Localized version of the angular integration bound. No derivatives
outside the requested observation set are priced. -/
theorem flight_integrated_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {O : Set X} (op : IsOpen O) {K : Set X} (inside : K ⊆ O) {f : X → X → V}
    (rows : ∀ m, Nonempty (MaterialIntegralRows m ⟨1,one_pos⟩ O volume f))
    (N : ℕ) (w : Pos) {s B c : ℝ} (hs : 0 < s) (hb : 0 ≤ B) (hc : 0 < c)
    (pay : ∀ x ∈ K, ∀ y, ∀ k ≤ N,
      (s*(w:ℝ)^k)*‖iteratedFDeriv ℝ k (f y) x‖ ≤ B * Real.exp (-c*‖y‖^2)) :
    ForcingJet N w O K (fun x => s • ∫ y, f y x) (B*normalEnvelopeMass n c) := by
  have reg := materialIntegral_smooth op rows
  obtain ⟨R⟩ := rows N
  refine ⟨reg.const_smul s,(reg.const_smul s).of_le (by simp),
    mul_nonneg hb (normalEnvelopeMass_nonneg ..),?_⟩
  intro k hk x hx
  have diff : ContDiffAt ℝ k (fun z => ∫ y, f y z) x :=
    (reg.contDiffAt (op.mem_nhds (inside hx))).of_le (by simp)
  change (w:ℝ)^k * ‖iteratedFDeriv ℝ k (s • (fun z => ∫ y, f y z)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply diff,norm_smul,Real.norm_of_nonneg hs.le,
    R.integral_jet hk (inside hx),mul_left_comm,← mul_assoc]
  let factor := s*(w:ℝ)^k
  have pos : 0 < factor := mul_pos hs (pow_pos w.property k)
  have upper : ∀ y, ‖iteratedFDeriv ℝ k (f y) x‖ ≤
      factor⁻¹ * (B * Real.exp (-c*‖y‖^2)) :=
    fun y => (le_inv_mul_iff₀ pos).mpr (pay x hx y k hk)
  have bound := norm_integral_le_of_norm_le
    (((integrable_floor_gaussian n hc).const_mul B).const_mul factor⁻¹)
    (ae_of_all _ upper)
  apply (mul_le_mul_of_nonneg_left bound pos.le).trans
  rw [integral_const_mul,integral_const_mul,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
  exact le_rfl

#print axioms flight_integrated_support

section Part
variable {Z Y Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] [MeasurableSpace Θ] {N : ℕ} {v : Pos} {O : Set Z} {μ : Measure Θ}

-- The linear restriction of SpatialMaterialRows, used here on the
-- physical observation ball instead of an existential neighbourhood.
private def flight_linear_part {f : Θ → Z → Y} {U : Set Z}
    (R : MaterialIntegralRows N v U μ f) (op : IsOpen O) (inside : O ⊆ U) (T : Y →L[ℝ] Y) :
    MaterialIntegralRows N v O μ (fun θ x ↦ T (f θ x)) where
  openDomain := op
  regular := R.regular.mono (fun θ hθ ↦ T.contDiff.comp_contDiffOn (hθ.mono inside))
  measurable j hj x hx := by
    let ev := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j ↦ Z) Y Y T
    exact (ev.continuous.comp_aestronglyMeasurable (R.measurable j hj x (inside hx))).congr
      (R.regular.mono (fun θ hθ ↦ (T.iteratedFDeriv_comp_left
        (hθ.contDiffAt (R.openDomain.mem_nhds (inside hx))) (by simp)).symm))
  envelope j θ := ‖T‖ * R.envelope j θ
  integrable j hj := (R.integrable j hj).const_mul _
  nonnegative j hj := (R.nonnegative j hj).mono (fun _ h ↦ mul_nonneg (norm_nonneg _) h)
  bound j hj := by
    filter_upwards [R.regular,R.bound j hj] with θ reg price
    intro x hx
    change (v:ℝ)^j*‖iteratedFDeriv ℝ j (T ∘ f θ) x‖ ≤ _
    rw [T.iteratedFDeriv_comp_left (reg.contDiffAt (R.openDomain.mem_nhds (inside hx))) (by simp)]
    calc
      _ ≤ (v:ℝ)^j*(‖T‖*‖iteratedFDeriv ℝ j (f θ) x‖) :=
        mul_le_mul_of_nonneg_left (T.norm_compContinuousMultilinearMap_le _) (pow_nonneg v.property.le _)
      _ = ‖T‖*((v:ℝ)^j*‖iteratedFDeriv ℝ j (f θ) x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (price x (inside hx)) (norm_nonneg _)

end Part

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

local notation "Cov" => StrongDual ℝ S

/-- The integration identity at a fixed physical width. The polynomial
is expressed in the actual source coordinates and keeps every signed
moment, including the uncut term of grade zero. -/
theorem flight_diagonal_integral (a : I) (t : MeanIntensityField A) (E₀ : G.Coefficients a t)
    (O : Set X) (cover : «D».support ⊆ O) (insideO : O ⊆ «D».domain)
    (v : Pos) (d : ℝ) (ℓ m q : ℕ) {B c : ℝ} (hb : 0 ≤ B) (hc : 0 < c)
    (patch : ∀ l, Nonempty (MaterialIntegralRows l ⟨1,one_pos⟩ O volume
      (fun y x => ((G.mother pol a).atNativeCenter x).physicalAmplitude t y d)))
    (pay : ∀ z ∈ «D».support, ∀ y, ∀ k ≤ m,
      let err := fun x => (G.transport a) (((G.mother pol a).atNativeCenter x).physicalAmplitude t y d) -
        ∑ j ∈ Finset.range (q+1), d^j • ∑ r ∈ Finset.range (q-j+1), d^r • G.nativeReading pol a t j r y x
      ((v:ℝ)^ℓ*(v:ℝ)^k)*‖iteratedFDeriv ℝ k err z‖ ≤ B*Real.exp (-c*‖y‖^2)) :
    let L := G.mother pol a
    (∀ z ∈ O, Integrable (fun y => (L.atNativeCenter z).physicalAmplitude t y d) L.nativeMeasure) ∧
    ForcingJet m v O «D».support (fun x =>
      let src := L.atNativeCenter x
      (v:ℝ)^ℓ • (src.transport (∫ y, src.physicalAmplitude t y d ∂src.nativeMeasure) -
        ∑ l ∈ Finset.range (q+1), d^l • src.toTaylor.coefficient t l)) (B*normalEnvelopeMass n c) := by
  classical
  intro L
  let T := (G.transport a).toContinuousLinearMap
  let phys := fun (y x : X) => (L.atNativeCenter x).physicalAmplitude t y d
  let row := fun j l => G.nativeReading pol a t j l
  let poly := fun j (y x : X) => ∑ l ∈ Finset.range (q-j+1), d^l • row j l y x
  let total := fun (y x : X) => ∑ j ∈ Finset.range (q+1), d^j • poly j y x
  let gap := fun (y x : X) => T (phys y x) - total y x
  let Key := Unit ⊕ ((j : Fin (q+1)) × Fin (q-j.val+1))
  let part : Key → X → X → Cov
    | .inl _ => fun y x => T (phys y x)
    | .inr ⟨j,l⟩ => fun y x => (-(d^j.val*d^l.val)) • row j.val l.val y x
  have same (y x : X) : gap y x = ∑ u : Key, part u y x := by
    let term := fun (j l : ℕ) ↦ (d^j*d^l) • row j l y x
    have byFin : total y x = ∑ j : Fin (q+1), ∑ l : Fin (q-j.val+1), term j.val l.val := by
      change (∑ j ∈ Finset.range (q+1), d^j • poly j y x) = _
      rw [Finset.sum_range (fun j ↦ d^j • poly j y x)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [poly,Finset.smul_sum,smul_smul]
      exact Finset.sum_range (fun l ↦ term j.val l)
    have negTerm (j l : ℕ) : (-(d^j*d^l)) • row j l y x = -term j l :=
      neg_smul (d^j*d^l) (row j l y x)
    simp only [gap,byFin,Key,Fintype.sum_sum_type,Fintype.sum_sigma,Finset.sum_const,
      Finset.card_univ,Fintype.card_unit,one_nsmul,part,negTerm,
      Finset.sum_neg_distrib]
    abel
  have op : IsOpen O := (patch 0).some.openDomain
  have allRows (l : ℕ) : Nonempty (MaterialIntegralRows l ⟨1,one_pos⟩ O volume gap) := by
    obtain ⟨R⟩ := patch l
    have native (i h : ℕ) : Nonempty (MaterialIntegralRows l ⟨1,one_pos⟩ «D».domain volume (row i h)) := by
      obtain ⟨_,_,buy⟩ := G.exists_nativeReading_rows pol a t E₀ i h l
      obtain ⟨S,_⟩ := buy ⟨1,one_pos⟩ le_rfl
      exact ⟨S⟩

    let piece (u : Key) : MaterialIntegralRows l ⟨1,one_pos⟩ O volume (part u) := by
      rcases u with _ | ⟨j,h⟩
      · exact flight_linear_part R op Subset.rfl T
      · exact flight_linear_part (native j.val h.val).some op insideO
          ((-(d^j.val*d^h.val)) • ContinuousLinearMap.id ℝ _)
    exact ⟨MaterialIntegralRows.finiteSum piece op gap (fun x _ y => same y x)⟩
  have rowI (j l : ℕ) (x : X) (hx : x ∈ O) : Integrable (fun y ↦ row j l y x) volume := by
    obtain ⟨_,_,buy⟩ := G.exists_nativeReading_rows pol a t E₀ j l 0
    obtain ⟨R,_⟩ := buy ⟨1,one_pos⟩ le_rfl
    exact R.value_integrable (insideO hx)
  have intP (x : X) (hx : x ∈ O) : Integrable (fun y => phys y x) volume :=
    (patch 0).some.value_integrable hx
  refine ⟨intP,?_⟩
  have jet := flight_integrated_support op cover allRows m v (pow_pos v.property ℓ) hb hc pay
  refine ForcingJet.congr op cover jet ?_
  intro x hx
  apply congrArg (fun u : Cov => (v:ℝ)^ℓ • u)
  let srcX := L.atNativeCenter x
  have inn (j : ℕ) : Integrable (fun y ↦ poly j y x) volume :=
    integrable_finsetSum _ (fun l _ ↦ (rowI j l x hx).smul (d^l))
  have out : Integrable (fun y ↦ total y x) volume :=
    integrable_finsetSum _ (fun j _ ↦ (inn j).smul (d^j))
  have integralPoly : (∫ y, total y x) = ∑ l ∈ Finset.range (q+1), d^l • srcX.toTaylor.coefficient t l := by
    rw [←srcX.toTaylor.triangular_center_polynomial t q d]
    change (∫ y, ∑ j ∈ Finset.range (q+1), d^j • poly j y x) = _
    have intJ (j : ℕ) : Integrable (fun y ↦ d^j • poly j y x) volume := (inn j).smul (d^j)
    rw [integral_finsetSum _ (fun j _ ↦ intJ j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul]
    apply congrArg (fun v : StrongDual ℝ S ↦ d^j • v)
    change (∫ y, ∑ l ∈ Finset.range (q-j+1), d^l • row j l y x) = _
    have intL (l : ℕ) : Integrable (fun y ↦ d^l • row j l y x) volume := (rowI j l x hx).smul (d^l)
    rw [integral_finsetSum _ (fun l _ ↦ intL l)]
    apply Finset.sum_congr rfl
    intro l _
    rw [integral_smul]
    exact congrArg (fun v : StrongDual ℝ S ↦ d^l • v) (srcX.moment_eq_integral t j l).symm
  change (G.transport a) (∫ y, phys y x) - _ = ∫ y, T (phys y x) - total y x
  rw [←integralPoly,integral_sub (T.integrable_comp (intP x hx)) out,
    T.integral_comp_comm (intP x hx)] <;> rfl

#print axioms flight_diagonal_integral
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
