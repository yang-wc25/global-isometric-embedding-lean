import CriticalEmbedding.Feedback.PhysicalHistoryMean

/-! Sum the signed physical history with prior numerical prices. At
grade j the factor (d/v)^j exactly completes the Taylor order missing
from the remaining polynomial. The table of the actual Gaussian family
is used both for the finite grouping and for the positive-width mean. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev combinedMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev combinedMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev combinedMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] combinedMapNorm combinedMapSeminorm combinedMapSpace

private abbrev combinedMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev combinedMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := combinedMapNorm A B
  infer_instance

attribute [local instance 2300] combinedMapOpNorm combinedMapTopology

private abbrev combinedDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] combinedDualSeminorm

private abbrev combinedFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev combinedFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] combinedFormNorm combinedFormSeminorm

private abbrev combinedFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] combinedFormSpace


namespace SpatialGaussianFamily

/-- This scaling restores the total Taylor order without changing the
cutoff power. The latter only needs d/v ≤ 1. -/
theorem history_grade_gain {degree j : ℕ} (fit : j ≤ degree)
    {δ ρ C : ℝ} (pos : 0 ≤ δ) (small : δ ≤ 1) (nn : 0 ≤ ρ) (hc : 0 ≤ C) :
    |δ^j| * (C*(δ^(degree-j+1)+ρ)) ≤ C*(δ^(degree+1)+ρ) := by
  rw [abs_of_nonneg (pow_nonneg pos _),mul_left_comm,mul_add,← pow_add,
    show j+(degree-j+1)=degree+1 by omega]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_left nn
    (pow_le_one₀ pos small))) hc

#print axioms history_grade_gain

variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
local notation "table" => (G.table pol)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator

/-- Finite grouping of the actual table, retaining the original
zeroth normal difference as well as the newly bought positive grades.
This is the finite algebra of SpatialMaterialRows, independent of its
state-dependent neighbourhood and price. -/
theorem flight_history_polynomial (d : ℝ) (z : «D».domain) :
    (∑ h ∈ Finset.range (degree+1), d^h • ∑ l ∈ Finset.range (degree-h+1),
      d^l • (G.table pol).operator l (history h).2 z) =
    «D».readGlobalMeanTensor T z.1 + ∑ l ∈ Finset.range (degree+1),
      d^l • «D».materialMeanDifference A table T C l z.1 := by
  classical
  let f := fun h l : ℕ ↦ d^(h+l) • (G.table pol).operator l (history h).2 z
  let coeff := fun k ↦ ∑ l : Fin (k+1), (G.table pol).operator l.val (history (k-l.val)).2 z
  have group : (∑ h ∈ Finset.range (degree+1), d^h • ∑ l ∈ Finset.range (degree-h+1),
      d^l • (G.table pol).operator l (history h).2 z) = ∑ k ∈ Finset.range (degree+1), d^k • coeff k := by
    calc
      _ = ∑ h ∈ Finset.range (degree+1), ∑ l ∈ Finset.range (degree+1-h), f h l := by
        apply Finset.sum_congr rfl
        intro h hh
        have eq : degree+1-h = degree-h+1 := by have := Finset.mem_range.mp hh; omega
        simp only [eq,f,Finset.smul_sum,smul_smul,pow_add]
      _ = ∑ k ∈ Finset.range (degree+1), ∑ h ∈ Finset.range (k+1), f h (k-h) :=
        (Finset.sum_range_diag_flip (degree+1) f).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        let g := fun l : ℕ ↦ d^k • (G.table pol).operator l (history (k-l)).2 z
        have refl : (∑ h ∈ Finset.range (k+1), f h (k-h)) =
            ∑ h ∈ Finset.range (k+1), g (k+1-1-h) := by
          apply Finset.sum_congr rfl
          intro h hh
          have le : h ≤ k := by have := Finset.mem_range.mp hh; omega
          simp only [f,g,Nat.add_sub_cancel,Nat.sub_sub_self le,Nat.add_sub_of_le le]
        rw [refl,Finset.sum_range_reflect]
        simp only [coeff,Finset.smul_sum]
        exact Finset.sum_range g
  obtain ⟨base,higher⟩ := «D».materialMeanDifference_coefficients A table T C z
  have zero : coeff 0 = «D».readGlobalMeanTensor T z.1 + «D».materialMeanDifference A table T C 0 z.1 := by
    change (∑ l : Fin 1, (G.table pol).operator l.val (history (0-l.val)).2 z) = _
    rw [Fin.sum_univ_one]
    exact sub_eq_iff_eq_add.mp base
  have succ (k : ℕ) : coeff (k+1) = «D».materialMeanDifference A table T C (k+1) z.1 := by
    change (∑ j : Fin ((k+1)+1), (G.table pol).operator j.val (history ((k+1)-j.val)).2 z) = _
    rw [Fin.sum_univ_succ]
    simpa only [Fin.val_zero,Fin.val_succ,Nat.sub_zero] using sub_eq_zero.mp (higher k)
  rw [group,Finset.sum_range_succ',Finset.sum_range_succ' (f := fun l ↦ d^l • «D».materialMeanDifference A table T C l z.1)]
  simp only [zero,succ,pow_zero,one_smul]
  abel


#print axioms flight_history_polynomial

/-- The signed triangular error at a single positive width. The coefficient
price depends on the fixed label count, never the actual set of labels. -/
theorem paid_history_integral (v : Pos) (d : ℝ) (hd : 0 < d) (small : d/(v:ℝ) ≤ 1)
    (O : Set X) (op : IsOpen O) (cover : «D».support ⊆ O) (inside : O ⊆ «D».domain)
    (m count : ℕ) (size : Fintype.card I ≤ count)
    (fee : Fin (degree+1) → ℝ) (nn : ∀ j, 0 ≤ fee j) {tail : ℝ} (nt : 0 ≤ tail)
    (paid : ∀ (j : Fin (degree+1)) (a : I),
      let t := (history j.val).2
      let L := G.mother pol a
      (∀ z ∈ O, Integrable (fun y => (L.atNativeCenter z).physicalAmplitude t y d) L.nativeMeasure) ∧
      ForcingJet m v O «D».support (fun x =>
        let src := L.atNativeCenter x
        (v:ℝ)^j.val • (src.transport (∫ y, src.physicalAmplitude t y d ∂src.nativeMeasure) -
          ∑ l ∈ Finset.range (degree-j.val+1), d^l • src.toTaylor.coefficient t l))
        (fee j*((d/(v:ℝ))^(degree-j.val+1)+tail))) :
    let desired := fun x => «D».readGlobalMeanTensor T x +
      ∑ l ∈ Finset.range (degree+1), d^l • «D».materialMeanDifference A table T C l x
    ForcingJet m v O «D».support (G.historyIntegral pol T C degree d - desired)
      (((count:ℝ)*∑ j, fee j)*((d/(v:ℝ))^(degree+1)+tail)) := by
  classical
  intro desired
  let J := Fin (degree+1)
  let hist := fun (j : J) => (history j.val).2
  let packet : MeanIntensityField A := fun z b l => ∑ j : J, d^j.val * (history j.val).2 z b l
  let src := fun (a : I) (x : X) ↦ (G.mother pol a).atNativeCenter x
  let f := fun (j : J) (a : I) (x y : X) ↦ (src a x).physicalAmplitude (hist j) y d
  let P := fun (j : J) (a : I) (x : X) ↦ ∑ l ∈ Finset.range (degree-j.val+1),
    d^l • (src a x).toTaylor.coefficient (hist j) l
  let totalValue := fun (j : J) (a : I) (x : X) ↦ (src a x).transport (∫ y, f j a x y ∂(src a x).nativeMeasure)
  let diff := fun (j : J) (a : I) x ↦ totalValue j a x - P j a x
  have intensity (L : MaterialPrimarySource A) (x : X) :
      L.siteIntensity packet x = ∑ j : J, d^j.val * L.siteIntensity (hist j) x := by
    cases hsite : L.site x with
    | none => simp [MaterialPrimarySource.siteIntensity,hsite]
    | some label =>
      rcases label with ⟨w,b,l⟩
      simp [MaterialPrimarySource.siteIntensity,hsite,packet,hist,J]
  have amplitude (a : I) (x y : X) :
      (src a x).physicalAmplitude packet y d = ∑ j : J, d^j.val • f j a x y := by
    simp only [f,MaterialPrimarySource.physicalAmplitude,intensity,Finset.sum_mul,Finset.sum_smul,smul_smul,mul_assoc]
  have continuum (a : I) (x : X) (hx : x ∈ O) : (src a x).transport
      (∫ y, (src a x).physicalAmplitude packet y d ∂(src a x).nativeMeasure) =
      ∑ j : J, d^j.val • totalValue j a x := by
    have intJ (j : J) : Integrable (fun y ↦ d^j.val • f j a x y) (src a x).nativeMeasure :=
      ((paid j a).1 x hx).smul (d^j.val)
    rw [funext (amplitude a x),integral_finsetSum _ (fun j _ ↦ intJ j)]
    simp only [integral_smul,map_sum,map_smul,totalValue]
  have tableSum (z : «D».domain) (t : MeanIntensityField A) (l : ℕ) :
      (G.table pol).operator l t z = ∑ a, (src a z.1).toTaylor.coefficient t l := by
    let term := fun u : (b : Fin (A z).count) × Fin ((A z).menu b).count ↦ ((G.table pol).source z u.1 u.2).toTaylor.coefficient t l
    calc
      _ = ∑ u, term u := (Fintype.sum_sigma term).symm
      _ = ∑ a, term (G.labels z a) := ((G.labels z).sum_comp term).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        change ((G.mother pol ((G.labels z).symm (G.labels z a))).atNativeCenter z.1).toTaylor.coefficient t l = _
        rw [Equiv.symm_apply_apply]
  have regroup (z : «D».domain) : (∑ a : I, ∑ j : J, d^j.val • P j a z.1) =
      «D».readGlobalMeanTensor T z.1 + ∑ l ∈ Finset.range (degree+1), d^l • «D».materialMeanDifference A table T C l z.1 := by
    rw [←G.flight_history_polynomial pol T C degree d z,Finset.sum_comm]
    dsimp only [P,hist,J]
    rw [Finset.sum_range (fun j ↦ d^j • ∑ l ∈ Finset.range (degree-j+1),
      d^l • (G.table pol).operator l (history j).2 z)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tableSum,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]

  let δ := d/(v:ℝ)
  have pd : 0 ≤ δ := div_nonneg hd.le v.property.le
  let gain := δ^(degree+1)+tail
  have ng : 0 ≤ gain := add_nonneg (pow_nonneg pd _) nt
  have stage (a : I) (j : J) : ForcingJet m v O «D».support
      (fun x => d^j.val • diff j a x) (fee j*gain) := by
    have raw := ForcingJet.scale op cover (δ^j.val) (paid j a).2
    have inc := history_grade_gain (Nat.le_of_lt_succ j.isLt) pd small nt (nn j)
    refine ForcingJet.congr op cover (raw.increase inc) ?_
    intro x _
    change d^j.val • diff j a x = δ^j.val • ((v:ℝ)^j.val • diff j a x)
    rw [smul_smul,← mul_pow,show δ*(v:ℝ)=d from div_mul_cancel₀ _ v.property.ne']
  let row := fun (a : I) (x : X) => ∑ j : J, d^j.val • diff j a x
  have single (a : I) : ForcingJet m v O «D».support (row a) ((∑ j,fee j)*gain) := by
    rw [Finset.sum_mul]
    exact ForcingJet.sum op cover Finset.univ (fun j : J => fun x => d^j.val • diff j a x)
      (fun j => fee j*gain) (fun j _ => stage a j)
  have whole := ForcingJet.sum op cover Finset.univ row (fun _ => (∑ j,fee j)*gain)
    (fun a _ => single a)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at whole
  have upper : (Fintype.card I:ℝ)*(∑ j,fee j)*gain ≤ (count:ℝ)*(∑ j,fee j)*gain :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast size)
      (Finset.sum_nonneg fun j _ => nn j)) ng
  refine ForcingJet.congr op cover (whole.increase upper) ?_
  intro x hx
  change (∑ a : I, (src a x).transport (∫ y, (src a x).physicalAmplitude packet y d ∂(src a x).nativeMeasure)) -
    («D».readGlobalMeanTensor T x + ∑ l ∈ Finset.range (degree+1), d^l • «D».materialMeanDifference A table T C l x) =
      ∑ a : I, ∑ j : J, d^j.val • diff j a x
  rw [←regroup ⟨x,inside hx⟩]
  simp only [fun a => continuum a x hx,diff,smul_sub,Finset.sum_sub_distrib]

#print axioms paid_history_integral

/-- Use the original intensity, including the positive reserve, for the
chart mean. Restrict the estimate to the smaller observation width only
at this last windowing step. The factor contributed by the readout uses
the fixed stress tensor, independent of the realization. -/
theorem paid_history_window (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : «D».stress = tensor)
    (v d : Pos) (small : (d:ℝ)/(v:ℝ) ≤ 1)
    (O : Set X) (op : IsOpen O) (cover : «D».support ⊆ O) (inside : O ⊆ «D».domain)
    (m count : ℕ) (size : Fintype.card I ≤ count)
    (fee : Fin (degree+1) → ℝ) (nn : ∀ j, 0 ≤ fee j) {tail : ℝ} (nt : 0 ≤ tail)
    (paid : ∀ (j : Fin (degree+1)) (a : I),
      let t := (history j.val).2
      let L := G.mother pol a
      (∀ z ∈ O, Integrable (fun y => (L.atNativeCenter z).physicalAmplitude t y d) L.nativeMeasure) ∧
      ForcingJet m v O «D».support (fun x =>
        let src := L.atNativeCenter x
        (v:ℝ)^j.val • (src.transport (∫ y, src.physicalAmplitude t y d ∂src.nativeMeasure) -
          ∑ l ∈ Finset.range (degree-j.val+1), (d:ℝ)^l • src.toTaylor.coefficient t l))
        (fee j*(((d:ℝ)/(v:ℝ))^(degree-j.val+1)+tail)))
    (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (positive : ∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (cut : X → ℝ) {cost : ℝ} (mask : ForcingJet m d «D».domain «D».domain cut cost)
    (off : ∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0) :
    let read := normalMeanStressReader tensor
    let w := polynomialNormalDifference «D» A table T C d degree
    let approx := fun x => cut x • read («D».readGlobalMeanTensor T x + w x)
    let actual := fun x => cut x • G.historyMean pol T C degree d x
    let budget := ((count:ℝ)*∑ j,fee j)*(((d:ℝ)/(v:ℝ))^(degree+1)+tail)
    ForcingJet m d «D».domain «D».support (approx - actual)
      ((2:ℝ)^m*cost*(‖read‖*budget)) := by
  subst tensor
  intro read w approx actual budget
  have identity := G.history_mean_identity pol T C degree d cap positive
  let f := fun x => «D».readGlobalMeanTensor T x + w x
  let g := G.historyIntegral pol T C degree d
  have jet : ForcingJet m v O «D».support (g-f) budget :=
    G.paid_history_integral pol T C degree v d d.property small O op cover inside m count size fee nn nt paid
  have dv := (div_le_one v.property).mp small
  have narrow : ForcingJet m d O «D».support (g-f) budget := by
    refine ⟨jet.smooth,jet.budget.1,jet.budget.2.1,?_⟩
    intro j hj x hx
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le dv j)
      (norm_nonneg _)).trans (jet.budget.2.2 j hj x hx)
  have here : ForcingJet m d O «D».support cut cost :=
    ⟨mask.smooth.mono inside,(mask.smooth.mono inside).of_le (by simp),mask.budget.2.1,
      fun j hj z hz => mask.budget.2.2 j hj z («D».buffered hz)⟩
  have measured : ForcingJet m d O «D».support (approx - actual)
      ((2:ℝ)^m*cost*(‖read‖*budget)) := by
    refine ForcingJet.congr op cover (ForcingJet.neg op cover (ForcingJet.product op cover here
      (ForcingJet.linear op cover read narrow))) ?_
    intro z hz
    change cut z • read (f z) - cut z • G.historyMean pol T C degree d z =
      -(cut z • read (g z - f z))
    rw [identity (inside hz),map_sub,smul_sub,neg_sub] <;> rfl
  have reg : ContDiffOn ℝ ∞ (approx - actual) «D».domain := by
    intro z hz
    by_cases active : z ∈ «D».support
    · exact (measured.smooth.contDiffAt (op.mem_nhds (cover active))).contDiffWithinAt
    · have dead : approx - actual =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [«D».openDomain.mem_nhds hz,«D».compact.isClosed.isOpen_compl.mem_nhds active]
          with y hy away
        change cut y • (read (f y) : ChartForm X) - cut y • G.historyMean pol T C degree d y = 0
        rw [off y hy away]
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v₁
        change (0:ℝ) * read (f y) u v₁ - (0:ℝ) * G.historyMean pol T C degree d y u v₁ = 0
        rw [zero_mul,zero_mul,sub_zero]
      exact (contDiffAt_const.congr_of_eventuallyEq dead).contDiffWithinAt
  exact ⟨reg,reg.of_le (by simp),measured.budget.2.1,measured.budget.2.2⟩

#print axioms paid_history_window

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
