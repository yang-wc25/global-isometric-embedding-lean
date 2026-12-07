import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Module
import GlobalEmbedding.Paper.SchwartzLatticePeriodization
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Constructions
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic

/-!
# Arbitrary-order translated lattice quadrature

This section proves the spatial lattice step with the original Euclidean volume.
For every dimension and requested power, one positive constant is chosen before
the Schwartz function, the mesh, and the translation.  The grid sum is the actual
translated lattice sum of that same function.  The analytic price is the finite
sum of the L1 norms of its genuine iterated Frechet derivatives.

The periodization is reused from the pinned globalEmbedding dependency.  Its
Fourier coefficients are identified by an explicit fundamental-domain argument.
The nonzero Fourier tail uses the pinned Mathlib derivative estimate and lattice
summability.  No compact-support replacement, probabilistic quadrature, or
change of the spatial source measure enters this section.  Dimension zero is
included throughout.

The physical Gaussian/angle integrand and its uniform L1 derivative prices are
supplied by the separate material/jet modules; this theorem does not assume
those prices for free.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped FourierTransform SchwartzMap BigOperators ENNReal

namespace CriticalEmbedding.Endpoint

private abbrev GridSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def intVec (n : ℕ) (z : Fin n → ℤ) : GridSpace n :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

private def intLattice (n : ℕ) : Submodule ℤ (GridSpace n) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

private def intLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ intLattice n := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let g : (Fin n → ℤ) → intLattice n := fun m => ⟨intVec n m, by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    exact ⟨m i, by simp [b, intVec]⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro m k he
    funext i
    have h : (m i : ℝ) = (k i : ℝ) :=
      congrArg (fun z : intLattice n => (z : GridSpace n) i) he
    exact_mod_cast h
  · intro z
    have hi (i : Fin n) : ∃ m : ℤ, (m : ℝ) = (z : GridSpace n) i := by
      have H := (b.mem_span_iff_repr_mem ℤ (z : GridSpace n)).mp z.property i
      simpa [b] using H
    choose m hm using hi
    refine ⟨m, Subtype.ext ?_⟩
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    funext i
    exact hm i

private theorem intLatticeEquiv_coe (n : ℕ) (m : Fin n → ℤ) :
    ((intLatticeEquiv n m : intLattice n) : GridSpace n) = intVec n m := rfl

private theorem exists_torus_periodization (n : ℕ) (f : 𝓢(GridSpace n, ℂ)) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x : GridSpace n,
      F (fun i => ((x i : ℝ) : UnitAddCircle)) =
        ∑' z : Fin n → ℤ, f (x + intVec n z) := by
  classical
  letI : DiscreteTopology (intLattice n) := by unfold intLattice; infer_instance
  let P := GlobalEmbedding.Paper.schwartzLatticePeriodization (intLattice n) f
  have reg := GlobalEmbedding.Paper.schwartz_lattice_periodization_regular (intLattice n) f
  let Q : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun a i => (a i : UnitAddCircle)
  have hQ : IsOpenQuotientMap Q := IsOpenQuotientMap.piMap
    (fun _ : Fin n => (QuotientAddGroup.isOpenQuotientMap_mk :
      IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle)))
  have fiber (a b : Fin n → ℝ) (hab : Q a = Q b) :
      P (WithLp.toLp 2 a) = P (WithLp.toLp 2 b) := by
    have hz (i : Fin n) : ∃ k : ℤ, (k : ℝ) = a i - b i := by
      have h : (((a i - b i : ℝ) : UnitAddCircle)) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact congrFun hab i
      obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
      exact ⟨k, by simpa only [zsmul_eq_mul, mul_one] using hk⟩
    choose m hm using hz
    have add_lift : WithLp.toLp 2 b +
        ((intLatticeEquiv n m : intLattice n) : GridSpace n) = WithLp.toLp 2 a := by
      apply (EuclideanSpace.equiv (Fin n) ℝ).injective
      funext i
      change b i + (m i : ℝ) = a i
      linarith [hm i]
    rw [← add_lift]
    exact reg.2.2 (intLatticeEquiv n m) (WithLp.toLp 2 b)
  let pick : UnitAddTorus (Fin n) → (Fin n → ℝ) :=
    fun t => (hQ.surjective t).choose
  have hpick (t : UnitAddTorus (Fin n)) : Q (pick t) = t :=
    (hQ.surjective t).choose_spec
  let g : UnitAddTorus (Fin n) → ℂ := fun t => P (WithLp.toLp 2 (pick t))
  have agree (a : Fin n → ℝ) : g (Q a) = P (WithLp.toLp 2 a) :=
    fiber (pick (Q a)) a (hpick (Q a))
  have hg : Continuous g := by
    apply hQ.continuous_comp_iff.mp
    rw [show g ∘ Q = (fun a : Fin n → ℝ => P (WithLp.toLp 2 a)) from funext agree]
    exact reg.1.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
  refine ⟨⟨g,hg⟩, ?_⟩
  intro x
  calc
    g (Q (fun i => x i)) = P (WithLp.toLp 2 (fun i => x i)) := agree _
    _ = ∑' z : intLattice n, f (x + (z : GridSpace n)) := rfl
    _ = ∑' m : Fin n → ℤ, f (x + intVec n m) := by
      simpa only [intLatticeEquiv_coe] using
        ((intLatticeEquiv n).tsum_eq
          (fun z : intLattice n => f (x + (z : GridSpace n)))).symm

private theorem spatialGrid_mFourierCoeff_periodization (n : ℕ) (f : 𝓢(GridSpace n, ℂ))
    (F : C(UnitAddTorus (Fin n), ℂ))
    (hF : ∀ x : GridSpace n, F (fun i => ((x i : ℝ) : UnitAddCircle)) =
      ∑' z : Fin n → ℤ, f (x + intVec n z)) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff F k = 𝓕 (f : GridSpace n → ℂ) (intVec n k) := by
  classical
  let P := Fin n → ℝ
  let Z := Fin n → ℤ
  let castZ (z : Z) : P := fun i => (z i : ℝ)
  let q (x : P) : UnitAddTorus (Fin n) := fun i => (x i : UnitAddCircle)
  let χ (x : P) : ℂ := UnitAddTorus.mFourier (-k) (q x)
  let g (x : P) : ℂ := χ x * f (WithLp.toLp 2 x)
  let C₀ : Set P := {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}
  letI : AddAction Z P :=
    { vadd := fun z x => castZ z + x
      zero_vadd := fun x => by
        ext i
        change ((0 : ℤ) : ℝ) + x i = x i
        simp
      add_vadd := fun z w x => by
        ext i
        change (((z i + w i : ℤ) : ℝ) + x i) = (z i : ℝ) + ((w i : ℝ) + x i)
        simp [add_assoc] }
  letI : MeasurableConstVAdd Z P := ⟨fun z =>
    (measurable_const.add measurable_id : Measurable (fun x : P => castZ z + x))⟩
  letI : VAddInvariantMeasure Z P (volume : Measure P) :=
    ⟨fun z s _ => measure_preimage_add volume (castZ z) s⟩
  have hC : MeasurableSet C₀ := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hone (t : ℝ) : t ∈ Ioc (0 : ℝ) 1 ↔ ⌈t⌉ = (1 : ℤ) := by
    rw [Int.ceil_eq_iff]; norm_num
  have hfund : IsAddFundamentalDomain Z C₀ (volume : Measure P) := by
    apply IsAddFundamentalDomain.mk' hC.nullMeasurableSet
    intro x
    refine ⟨fun i => 1 - ⌈x i⌉, ?_, ?_⟩
    · intro i
      apply (hone _).2
      change ⌈(((1 - ⌈x i⌉ : ℤ) : ℝ) + x i)⌉ = 1
      rw [Int.ceil_intCast_add]; omega
    · intro z hz
      funext i
      have hz' := (hone _).1 (hz i)
      change ⌈((z i : ℝ) + x i)⌉ = 1 at hz'
      rw [Int.ceil_intCast_add] at hz'
      omega
  have hqz (z : Z) (x : P) : q (z +ᵥ x) = q x := by
    funext i
    change ((((z i : ℝ) + x i : ℝ) : UnitAddCircle)) = (x i : UnitAddCircle)
    have hz : ((z i : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨z i, by simp [zsmul_eq_mul]⟩
    rw [AddCircle.coe_add, hz, zero_add]
  have hχz (z : Z) (x : P) : χ (z +ᵥ x) = χ x :=
    congrArg (fun t => UnitAddTorus.mFourier (-k) t) (hqz z x)
  have hnorm (x : P) : ‖χ x‖ = 1 := by
    change ‖∏ i, fourier ((-k) i) (q x i)‖ = 1
    simp only [norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]
  have hc : Continuous χ := (UnitAddTorus.mFourier (-k)).continuous.comp
    (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i))
  have hint : Integrable (fun x : P => f (WithLp.toLp 2 x)) :=
    (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_of_integrable f.integrable
  have hg : Integrable g := hint.norm.mono' (hc.aestronglyMeasurable.mul hint.1)
    (.of_forall fun x => by simp only [g, norm_mul, hnorm, one_mul, le_refl])
  have hs (x : P) : F (q x) = ∑' z : Z, f (WithLp.toLp 2 (z +ᵥ x)) := by
    change F (fun i => ((x i : ℝ) : UnitAddCircle)) = _
    rw [show F (fun i => ((x i : ℝ) : UnitAddCircle)) =
      ∑' z : Z, f (WithLp.toLp 2 x + intVec n z) from hF (WithLp.toLp 2 x)]
    apply tsum_congr
    intro z
    apply congrArg f
    ext i
    change x i + (z i : ℝ) = (z i : ℝ) + x i
    exact add_comm _ _
  have hχexp (x : P) : χ x = Complex.exp
      ((↑(-2 * Real.pi * inner ℝ (WithLp.toLp 2 x) (intVec n k) : ℝ) : ℂ) * Complex.I) := by
    have hin : inner ℝ (WithLp.toLp 2 x) (intVec n k) = ∑ i, (k i : ℝ) * x i := by
      change inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (fun i => (k i : ℝ))) = _
      simpa [dotProduct] using
        (EuclideanSpace.inner_toLp_toLp (𝕜 := ℝ) x (fun i => (k i : ℝ)))
    change (∏ i, fourier (-(k i)) ((x i : ℝ) : UnitAddCircle)) = _
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
    rw [← Complex.exp_sum, hin]
    congr 1
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    UnitAddTorus.mFourierCoeff F k = ∫ x in C₀, χ x * F (q x) := by
      simpa only [zero_add, smul_eq_mul] using
        UnitAddTorus.mFourierCoeff_eq_integral
          (F : UnitAddTorus (Fin n) → ℂ) k (fun _ => 0)
    _ = ∫ x in C₀, ∑' z : Z, g (z +ᵥ x) := by
      apply setIntegral_congr_fun hC
      intro x _
      change χ x * F (q x) = ∑' z : Z, g (z +ᵥ x)
      rw [hs x, ← tsum_mul_left]
      apply tsum_congr
      intro z
      change χ x * _ = χ (z +ᵥ x) * _
      rw [hχz]
    _ = ∑' z : Z, ∫ x in C₀, g (z +ᵥ x) := by
      apply integral_tsum (μ := (volume : Measure P).restrict C₀)
      · intro z
        exact (hg.1.comp_quasiMeasurePreserving
          (measurePreserving_add_left (volume : Measure P) (castZ z)).quasiMeasurePreserving).restrict
      · change (∑' z : Z, ∫⁻ x in C₀, ‖g (z +ᵥ x)‖ₑ) ≠ ⊤
        rw [← hfund.lintegral_eq_tsum'' (fun x : P => ‖g x‖ₑ)]
        exact ne_of_lt hg.2
    _ = ∫ x : P, g x := (hfund.integral_eq_tsum'' g hg).symm
    _ = 𝓕 (f : GridSpace n → ℂ) (intVec n k) := by
      rw [Real.fourier_eq']
      let G (v : GridSpace n) : ℂ := Complex.exp
        ((↑(-2 * Real.pi * inner ℝ v (intVec n k) : ℝ) : ℂ) * Complex.I) • f v
      change (∫ x : P, g x) = ∫ v : GridSpace n, G v
      rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
        (MeasurableEquiv.toLp 2 P).measurableEmbedding G]
      apply integral_congr_ae
      exact .of_forall fun x => by simp only [g, G, hχexp, smul_eq_mul]

private theorem spatialGrid_hasSum_fourier (n : ℕ) (f : 𝓢(GridSpace n, ℂ))
    (F : C(UnitAddTorus (Fin n), ℂ))
    (hF : ∀ x : GridSpace n, F (fun i => ((x i : ℝ) : UnitAddCircle)) =
      ∑' z : Fin n → ℤ, f (x + intVec n z))
    (hFourier : Summable
      (fun k : Fin n → ℤ => 𝓕 (f : GridSpace n → ℂ) (intVec n k)))
    (t : GridSpace n) : HasSum (fun k : Fin n → ℤ =>
      𝓕 (f : GridSpace n → ℂ) (intVec n k) * UnitAddTorus.mFourier k
        (fun i => ((t i : ℝ) : UnitAddCircle)))
      (∑' z : Fin n → ℤ, f (t + intVec n z)) := by
  have hc : UnitAddTorus.mFourierCoeff (F : UnitAddTorus (Fin n) → ℂ) =
      fun k : Fin n → ℤ => 𝓕 (f : GridSpace n → ℂ) (intVec n k) :=
    funext (spatialGrid_mFourierCoeff_periodization n f F hF)
  have hs : Summable (UnitAddTorus.mFourierCoeff (F : UnitAddTorus (Fin n) → ℂ)) := by
    rw [hc]
    exact hFourier
  have he := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs
    (fun i => ((t i : ℝ) : UnitAddCircle))
  simpa only [hc, hF t, smul_eq_mul] using he

private theorem fourier_tail_intVec (n N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : SchwartzMap (GridSpace n) ℂ) (δ : ℝ),
      0 < δ → δ ≤ 1 →
      Summable (fun k : {k : Fin n → ℤ // k ≠ 0} =>
        ‖𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k.1)‖) ∧
      (∑' k : {k : Fin n → ℤ // k ≠ 0},
        ‖𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k.1)‖) ≤
        C * δ ^ N * ∑ j ∈ Finset.range (N+n+1+1),
          ∫ x, ‖iteratedFDeriv ℝ j (f : GridSpace n → ℂ) x‖ := by
  classical
  let m := N + n + 1
  let I := {k : Fin n → ℤ // k ≠ 0}
  let g : I → ℝ := fun k => ‖intVec n k.1‖⁻¹ ^ m
  letI : DiscreteTopology (intLattice n) := by unfold intLattice; infer_instance
  letI : IsZLattice ℝ (intLattice n) := by unfold intLattice; infer_instance
  have hr : Module.finrank ℤ (intLattice n) = n :=
    (ZLattice.rank ℝ (intLattice n)).trans finrank_euclideanSpace_fin
  have hm : Module.finrank ℤ (intLattice n) < m := by rw [hr]; dsimp [m]; omega
  have sg : Summable g := by
    have hall := ((intLatticeEquiv n).summable_iff).2
      (ZLattice.summable_norm_pow_inv (intLattice n) m hm)
    have h := hall.subtype (fun k : Fin n → ℤ => k ≠ 0)
    change Summable (fun k : I =>
      ‖((intLatticeEquiv n k.1 : intLattice n) : GridSpace n)‖⁻¹ ^ m) at h
    simpa only [g, intLatticeEquiv_coe] using h
  have hg (k : I) : 0 ≤ g k := by dsimp [g]; positivity
  have hS : 0 ≤ ∑' k : I, g k := tsum_nonneg hg
  refine ⟨(2:ℝ)^m * (1 + ∑' k : I, g k),
    mul_pos (by positivity) (by linarith), ?_⟩
  intro f δ hδ hδ₁
  let D : ℝ := ∑ j ∈ Finset.range (m+1),
    ∫ x, ‖iteratedFDeriv ℝ j (f : GridSpace n → ℂ) x‖
  have hD : 0 ≤ D := Finset.sum_nonneg
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  have hFT (w : GridSpace n) :
      ‖w‖^m * ‖𝓕 (f : GridSpace n → ℂ) w‖ ≤ (2:ℝ)^m * D := by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := (f : GridSpace n → ℂ))
      (K := ⊤) (N := ⊤) (f.smooth ⊤)
      (fun k j _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f k j)
      (k := 0) (n := m) le_top le_top w
    rw [Finset.sum_product] at h
    simpa [D, norm_iteratedFDeriv_zero] using h
  let c := (2:ℝ)^m * D * δ^N
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let F : I → ℝ := fun k => ‖𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k.1)‖
  have hpoint (k : I) : F k ≤ c * g k := by
    let v := intVec n k.1
    have hv : v ≠ 0 := by
      intro hz
      apply k.2
      funext i
      have hi := congrArg (fun x : GridSpace n => x i) hz
      change (k.1 i : ℝ) = 0 at hi
      exact_mod_cast hi
    have hvp : 0 < ‖v‖^m := pow_pos (norm_pos_iff.mpr hv) _
    have hd : 0 < δ^m := pow_pos hδ _
    have hw : ‖δ⁻¹ • v‖^m = ‖v‖^m / δ^m := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ, mul_pow, inv_pow]
      ring
    have hwF := hFT (δ⁻¹ • v)
    rw [hw] at hwF
    have he : ‖v‖^m * F k ≤ ((2:ℝ)^m * D) * δ^m := by
      apply (div_le_iff₀ hd).mp
      calc
        ‖v‖^m * F k / δ^m = (‖v‖^m / δ^m) * F k := by ring
        _ ≤ _ := hwF
    have ht : F k ≤ ((2:ℝ)^m * D * δ^m) / ‖v‖^m :=
      (le_div_iff₀ hvp).mpr (by simpa only [mul_comm (F k)] using he)
    have hp : δ^m ≤ δ^N :=
      pow_le_pow_of_le_one hδ.le hδ₁ (by dsimp [m]; omega)
    have hcoef : (2:ℝ)^m * D * δ^m ≤ c :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) hD)
    calc
      F k ≤ ((2:ℝ)^m * D * δ^m) / ‖v‖^m := ht
      _ = ((2:ℝ)^m * D * δ^m) * g k := by
        dsimp only [g, v]; rw [div_eq_mul_inv, inv_pow]
      _ ≤ c * g k := mul_le_mul_of_nonneg_right hcoef (hg k)
  have hmaj := sg.mul_left c
  have hsum : Summable F := Summable.of_norm_bounded hmaj (fun k => by
    have hFk : 0 ≤ F k := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hFk]
    exact hpoint k)
  refine ⟨hsum, ?_⟩
  calc
    (∑' k : I, F k) ≤ ∑' k : I, c * g k := hsum.tsum_le_tsum hpoint hmaj
    _ = c * ∑' k : I, g k := (sg.hasSum.mul_left c).tsum_eq
    _ ≤ c * (1 + ∑' k : I, g k) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    _ = (2:ℝ)^m * (1 + ∑' k : I, g k) * δ^N * D := by dsimp only [c]; ring

private theorem lattice_zero_split (n : ℕ) (a : (Fin n → ℤ) → ℂ)
    (h : Summable (fun k : {k : Fin n → ℤ // k ≠ 0} => ‖a k.1‖)) :
    Summable a ∧
      HasSum a ((∑' k : {k : Fin n → ℤ // k ≠ 0}, a k.1) + a 0) ∧
      ‖(∑' k, a k) - a 0‖ ≤
        ∑' k : {k : Fin n → ℤ // k ≠ 0}, ‖a k.1‖ := by
  classical
  let I := {k : Fin n → ℤ // k ≠ 0}
  have hs : Summable (fun k : I => a k.1) := h.of_norm
  have ht : HasSum
      (fun k : {k : Fin n → ℤ // k ∉ ({0} : Finset (Fin n → ℤ))} => a k.1)
      (∑' k : I, a k.1) := by
    have hp : (fun k : Fin n → ℤ => k ∉ ({0} : Finset (Fin n → ℤ))) =
        (fun k => k ≠ 0) := by
      funext k
      exact propext (not_congr Finset.mem_singleton)
    rw [hp]
    exact hs.hasSum
  have hz : HasSum a ((∑' k : I, a k.1) + a 0) := by
    simpa only [Finset.sum_singleton] using
      ((({0} : Finset (Fin n → ℤ)).hasSum_compl_iff (f := a)).mp ht)
  refine ⟨hz.summable, hz, ?_⟩
  have he : (∑' k, a k) - a 0 = ∑' k : I, a k.1 := by
    rw [hz.tsum_eq] <;> abel
  rw [he]
  exact norm_tsum_le_tsum_norm h

private theorem exists_schwartz_dilate (n : ℕ) (f : 𝓢(GridSpace n, ℂ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : 𝓢(GridSpace n, ℂ), (∀ x, g x = f (δ • x)) ∧
      ∀ w : GridSpace n, 𝓕 (g : GridSpace n → ℂ) w =
        (δ ^ n)⁻¹ • 𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • w) := by
  let e : GridSpace n ≃L[ℝ] GridSpace n :=
    (LinearEquiv.smulOfNeZero ℝ (GridSpace n) δ hδ.ne').toContinuousLinearEquiv
  let g : 𝓢(GridSpace n, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have hg (x : GridSpace n) : g x = f (δ • x) := rfl
  refine ⟨g, hg, ?_⟩
  intro w
  let H (v : GridSpace n) : ℂ := Complex.exp
    ((↑(-2 * Real.pi * inner ℝ v (δ⁻¹ • w) : ℝ) : ℂ) * Complex.I) • f v
  have hi (x : GridSpace n) :
      inner ℝ (δ • x) (δ⁻¹ • w) = inner ℝ x w := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ hδ.ne', one_mul]
  have hs (K : GridSpace n → ℂ) :
      (∫ x, K (δ • x)) = (δ ^ n)⁻¹ • ∫ x, K x := by
    simpa only [finrank_euclideanSpace_fin] using
      (MeasureTheory.Measure.integral_comp_smul_of_nonneg
        (volume : Measure (GridSpace n)) K δ (hR := hδ.le))
  calc
    𝓕 (g : GridSpace n → ℂ) w = ∫ x, H (δ • x) := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      exact .of_forall fun x => by simp only [H, hi, hg]
    _ = (δ ^ n)⁻¹ • ∫ x, H x := hs H
    _ = (δ ^ n)⁻¹ • 𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • w) := by
      rw [Real.fourier_eq']

private theorem hasSum_translated_scaled_lattice (n : ℕ)
    (f : 𝓢(GridSpace n, ℂ)) (δ : ℝ) (t : GridSpace n) (hδ : 0 < δ) :
    HasSum (fun k : Fin n → ℤ =>
      𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k) * UnitAddTorus.mFourier k
        (fun i => (((δ⁻¹ • t) i : ℝ) : UnitAddCircle)))
      ((δ ^ n) • ∑' z : Fin n → ℤ, f (t + δ • intVec n z)) := by
  classical
  obtain ⟨g, hg, hgFT⟩ := exists_schwartz_dilate n f δ hδ
  obtain ⟨C₀, _, hbound₀⟩ := fourier_tail_intVec n 0
  have hgTail : Summable (fun k : {k : Fin n → ℤ // k ≠ 0} =>
      ‖𝓕 (g : GridSpace n → ℂ) (intVec n k.1)‖) := by
    simpa only [inv_one, one_smul] using
      (hbound₀ g 1 zero_lt_one le_rfl).1
  have hgFourier : Summable
      (fun k : Fin n → ℤ => 𝓕 (g : GridSpace n → ℂ) (intVec n k)) :=
    (lattice_zero_split n
      (fun k : Fin n → ℤ => 𝓕 (g : GridSpace n → ℂ) (intVec n k)) hgTail).1
  obtain ⟨P, hP⟩ := exists_torus_periodization n g
  have hPoisson := spatialGrid_hasSum_fourier n g P hP hgFourier (δ⁻¹ • t)
  let x₀ : UnitAddTorus (Fin n) :=
    fun i => (((δ⁻¹ • t) i : ℝ) : UnitAddCircle)
  let a : (Fin n → ℤ) → ℂ := fun k =>
    𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k) * UnitAddTorus.mFourier k x₀
  have hδn : δ ^ n ≠ 0 := pow_ne_zero n hδ.ne'
  have hterm (k : Fin n → ℤ) :
      (δ ^ n) • (𝓕 (g : GridSpace n → ℂ) (intVec n k) *
        UnitAddTorus.mFourier k x₀) = a k := by
    rw [hgFT]
    dsimp only [a]
    rw [← smul_mul_assoc, smul_smul, mul_inv_cancel₀ hδn, one_smul]
  have hgrid (z : Fin n → ℤ) :
      g (δ⁻¹ • t + intVec n z) = f (t + δ • intVec n z) := by
    rw [hg, smul_add, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  have H := hPoisson.const_smul (δ ^ n)
  have ht : (fun k : Fin n → ℤ =>
      (δ ^ n) • (𝓕 (g : GridSpace n → ℂ) (intVec n k) *
        UnitAddTorus.mFourier k x₀)) = a := funext hterm
  have hs : (∑' z : Fin n → ℤ, g (δ⁻¹ • t + intVec n z)) =
      ∑' z : Fin n → ℤ, f (t + δ • intVec n z) := tsum_congr hgrid
  change HasSum (fun k : Fin n → ℤ =>
    (δ ^ n) • (𝓕 (g : GridSpace n → ℂ) (intVec n k) *
      UnitAddTorus.mFourier k x₀))
    ((δ ^ n) • ∑' z : Fin n → ℤ, g (δ⁻¹ • t + intVec n z)) at H
  rw [ht, hs] at H
  exact H

private theorem grid_error_le_tail (n : ℕ) (f : 𝓢(GridSpace n, ℂ))
    (δ : ℝ) (t : GridSpace n) (hδ : 0 < δ)
    (hs : Summable (fun k : {k : Fin n → ℤ // k ≠ 0} =>
      ‖𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k.1)‖)) :
    ‖(δ ^ n) • (∑' z : Fin n → ℤ, f (t + δ • intVec n z)) - ∫ x, f x‖ ≤
      ∑' k : {k : Fin n → ℤ // k ≠ 0},
        ‖𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k.1)‖ := by
  classical
  let I := {k : Fin n → ℤ // k ≠ 0}
  let x₀ : UnitAddTorus (Fin n) :=
    fun i => (((δ⁻¹ • t) i : ℝ) : UnitAddCircle)
  let a : (Fin n → ℤ) → ℂ := fun k =>
    𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k) * UnitAddTorus.mFourier k x₀
  have hSum : HasSum a
      ((δ ^ n) • ∑' z : Fin n → ℤ, f (t + δ • intVec n z)) :=
    hasSum_translated_scaled_lattice n f δ t hδ
  have hchar (k : Fin n → ℤ) : ‖UnitAddTorus.mFourier k x₀‖ = 1 := by
    change ‖∏ i, fourier (k i) (x₀ i)‖ = 1
    simp only [norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]
  have hnorm (k : Fin n → ℤ) :
      ‖a k‖ = ‖𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k)‖ := by
    simp only [a, norm_mul, hchar, mul_one]
  have hnfun : (fun k : I => ‖a k.1‖) =
      (fun k : I => ‖𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k.1)‖) :=
    funext (fun k => hnorm k.1)
  have ha : Summable (fun k : I => ‖a k.1‖) := by
    rw [hnfun]
    exact hs
  have hzeroGrid : intVec n (0 : Fin n → ℤ) = 0 := by
    ext i
    change ((0 : ℤ) : ℝ) = 0
    simp
  have hzero : a 0 = ∫ x : GridSpace n, f x := by
    simp only [a, hzeroGrid, smul_zero, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply, one_mul, mul_one]
    simpa using (Real.fourier_eq' (f : GridSpace n → ℂ) (0 : GridSpace n))
  calc
    ‖(δ ^ n) • (∑' z : Fin n → ℤ, f (t + δ • intVec n z)) - ∫ x, f x‖ =
        ‖(∑' k, a k) - a 0‖ :=
      (congrArg₂ (fun c d : ℂ => ‖c-d‖) hSum.tsum_eq hzero).symm
    _ ≤ ∑' k : I, ‖a k.1‖ := (lattice_zero_split n a ha).2.2
    _ = ∑' k : I, ‖𝓕 (f : GridSpace n → ℂ) (δ⁻¹ • intVec n k.1)‖ :=
      tsum_congr (fun k : I => hnorm k.1)

/-- A translated Euclidean grid approximates the original integral to every
prescribed power.  The constant is selected before the function, mesh, or
translation.  The derivative price uses precisely the same function and volume.
The statement includes dimension zero. -/
theorem exists_translated_lattice_quadrature_bound (n N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) (δ : ℝ)
        (t : EuclideanSpace ℝ (Fin n)), 0 < δ → δ ≤ 1 →
        ‖(δ ^ n) •
            (∑' z : Fin n → ℤ,
              f (t + δ • WithLp.toLp 2 (fun i => (z i : ℝ)))) -
            ∫ x, f x‖ ≤
          C * δ ^ N *
            ∑ j ∈ Finset.range (N+n+1+1),
              ∫ x, ‖iteratedFDeriv ℝ j
                (f : EuclideanSpace ℝ (Fin n) → ℂ) x‖ := by
  obtain ⟨C, hC, hbound⟩ := fourier_tail_intVec n N
  refine ⟨C, hC, ?_⟩
  intro f δ t hδ hδ₁
  obtain ⟨hs, hb⟩ := hbound f δ hδ hδ₁
  exact (grid_error_le_tail n f δ t hδ hs).trans hb

#print axioms exists_translated_lattice_quadrature_bound

end CriticalEmbedding.Endpoint

/-!
## The same quadrature constant for real Banach-valued fields

The codomain is selected after the scalar constant.  A norming real dual
functional reads the actual vector-valued error, commutes with its convergent
lattice sum and its original integral, and does not increase any derivative
price.  This directly includes complete spaces of covectors and higher jets.
-/

universe u

namespace CriticalEmbedding.Endpoint

private theorem real_translated_lattice_quadrature (n N : ℕ) (C : ℝ)
    (hC : ∀ (g : 𝓢(GridSpace n, ℂ)) (δ : ℝ) (t : GridSpace n),
      0 < δ → δ ≤ 1 →
      ‖(δ ^ n) • (∑' z : Fin n → ℤ, g (t + δ • intVec n z)) - ∫ x, g x‖ ≤
        C * δ ^ N * ∑ j ∈ Finset.range (N+n+1+1),
          ∫ x, ‖iteratedFDeriv ℝ j (g : GridSpace n → ℂ) x‖)
    (f : 𝓢(GridSpace n, ℝ)) (δ : ℝ) (t : GridSpace n)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ‖(δ ^ n) • (∑' z : Fin n → ℤ, f (t + δ • intVec n z)) - ∫ x, f x‖ ≤
      C * δ ^ N * ∑ j ∈ Finset.range (N+n+1+1),
        ∫ x, ‖iteratedFDeriv ℝ j (f : GridSpace n → ℝ) x‖ := by
  let g : 𝓢(GridSpace n, ℂ) := f.postcompCLM Complex.ofRealCLM
  let v : ℝ := ∑' z : Fin n → ℤ, f (t + δ • intVec n z)
  let w : ℝ := ∫ x, f x
  have hsum : (∑' z : Fin n → ℤ, g (t + δ • intVec n z)) = (v : ℂ) :=
    (RCLike.ofReal_tsum ℂ (fun z : Fin n → ℤ => f (t + δ • intVec n z))).symm
  have hint : (∫ x, g x) = (w : ℂ) :=
    Complex.ofRealLI.integral_comp_comm (μ := volume) (f : GridSpace n → ℝ)
  have hjet (j : ℕ) (x : GridSpace n) :
      ‖iteratedFDeriv ℝ j (g : GridSpace n → ℂ) x‖ =
      ‖iteratedFDeriv ℝ j (f : GridSpace n → ℝ) x‖ := by
    change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ (f : GridSpace n → ℝ)) x‖ = _
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left (i := j)
      f.smooth'.contDiffAt (mod_cast le_top)
  calc
    _ = ‖Complex.ofRealCLM ((δ ^ n) • v - w)‖ := (Complex.ofRealLI.norm_map _).symm
    _ = ‖(δ ^ n) • (∑' z : Fin n → ℤ, g (t + δ • intVec n z)) - ∫ x, g x‖ := by
      rw [hsum, hint, map_sub, map_smul] <;> rfl
    _ ≤ _ := by simpa only [hjet] using hC g δ t hδ hδ₁

private theorem summable_norm_translated_grid {B : Type u} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (n : ℕ) (f : 𝓢(GridSpace n, B)) (δ : ℝ) (t : GridSpace n)
    (hδ : 0 < δ) :
    Summable (fun z : Fin n → ℤ => ‖f (t + δ • intVec n z)‖) := by
  classical
  let e : GridSpace n ≃L[ℝ] GridSpace n :=
    (LinearEquiv.smulOfNeZero ℝ (GridSpace n) δ hδ.ne').toContinuousLinearEquiv
  let g : 𝓢(GridSpace n, B) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f
  let y : GridSpace n := δ⁻¹ • t
  letI : DiscreteTopology (intLattice n) := by unfold intLattice; infer_instance
  obtain ⟨v, hv, hm⟩ := GlobalEmbedding.Paper.schwartz_lattice_jet_majorant
    (intLattice n) g 0 (R := ‖y‖) (norm_nonneg y)
  have hL : Summable (fun z : intLattice n => ‖g (y + (z : GridSpace n))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hv
    intro z
    simpa only [norm_iteratedFDeriv_zero] using hm z y le_rfl
  have H := ((intLatticeEquiv n).summable_iff).2 hL
  change Summable (fun z : Fin n → ℤ =>
    ‖g (y + ((intLatticeEquiv n z : intLattice n) : GridSpace n))‖) at H
  have hval (z : Fin n → ℤ) : g (y + intVec n z) = f (t + δ • intVec n z) := by
    change f (δ • (δ⁻¹ • t + intVec n z)) = _
    rw [smul_add, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  simpa only [intLatticeEquiv_coe, hval] using H

private theorem unitDual_jetIntegral_le {n : ℕ} {B : Type u}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : SchwartzMap (GridSpace n) B) (ℓ : StrongDual ℝ B) (hℓ : ‖ℓ‖ ≤ 1) (j : ℕ) :
    (∫ x, ‖iteratedFDeriv ℝ j (f.postcompCLM ℓ : GridSpace n → ℝ) x‖) ≤
      ∫ x, ‖iteratedFDeriv ℝ j (f : GridSpace n → B) x‖ := by
  let g : SchwartzMap (GridSpace n) ℝ := f.postcompCLM ℓ
  have hg : Integrable (fun x => ‖iteratedFDeriv ℝ j (g : GridSpace n → ℝ) x‖) := by
    simpa only [pow_zero, one_mul] using
      (SchwartzMap.integrable_pow_mul_iteratedFDeriv volume g 0 j)
  have hf : Integrable (fun x => ‖iteratedFDeriv ℝ j (f : GridSpace n → B) x‖) := by
    simpa only [pow_zero, one_mul] using
      (SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f 0 j)
  apply integral_mono hg hf
  intro x
  change ‖iteratedFDeriv ℝ j (ℓ ∘ (f : GridSpace n → B)) x‖ ≤ _
  calc
    _ ≤ ‖ℓ‖ * ‖iteratedFDeriv ℝ j (f : GridSpace n → B) x‖ :=
      ℓ.norm_iteratedFDeriv_comp_left ((f.smooth ⊤).contDiffAt) (mod_cast le_top)
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hℓ

/-- The translated lattice estimate with one constant selected before the real
complete normed codomain.  Every term, integral and derivative belongs to the
same Banach-valued Schwartz function.  The zero space and dimension zero are
included; no coordinate-count or codomain-dependent price is introduced. -/
theorem exists_translated_lattice_quadrature_bound_banach (n N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
        ∀ (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) B) (δ : ℝ)
          (t : EuclideanSpace ℝ (Fin n)), 0 < δ → δ ≤ 1 →
          ‖(δ ^ n) •
              (∑' z : Fin n → ℤ,
                f (t + δ • WithLp.toLp 2 (fun i => (z i : ℝ)))) -
              ∫ x, f x‖ ≤
            C * δ ^ N *
              ∑ j ∈ Finset.range (N+n+1+1),
                ∫ x, ‖iteratedFDeriv ℝ j
                  (f : EuclideanSpace ℝ (Fin n) → B) x‖ := by
  obtain ⟨C, hC, hscalar⟩ := exists_translated_lattice_quadrature_bound n N
  refine ⟨C, hC, ?_⟩
  intro B _ _ _ f δ t hδ hδ₁
  let w : B := (δ ^ n) •
    (∑' z : Fin n → ℤ, f (t + δ • intVec n z)) - ∫ x, f x
  have hnormGrid := summable_norm_translated_grid n f δ t hδ
  have hs : Summable (fun z : Fin n → ℤ => f (t + δ • intVec n z)) :=
    hnormGrid.of_norm
  have hSum (ℓ : StrongDual ℝ B) :
      ℓ (∑' z : Fin n → ℤ, f (t + δ • intVec n z)) =
      ∑' z : Fin n → ℤ, ℓ (f (t + δ • intVec n z)) := ℓ.map_tsum hs
  have hInt (ℓ : StrongDual ℝ B) : ℓ (∫ x : GridSpace n, f x) =
      ∫ x : GridSpace n, ℓ (f x) :=
    (ℓ.integral_comp_comm (f.integrable : Integrable (f : GridSpace n → B))).symm
  have hread (ℓ : StrongDual ℝ B) :
      ℓ w = (δ ^ n) • (∑' z : Fin n → ℤ, ℓ (f (t + δ • intVec n z))) -
        ∫ x, ℓ (f x) := by
    dsimp only [w]
    rw [map_sub, map_smul, hSum, hInt]
  obtain ⟨ℓ, hℓ, hval⟩ := exists_dual_vector'' ℝ w
  have hv : ℓ w = ‖w‖ := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hval
  let g : 𝓢(GridSpace n, ℝ) := f.postcompCLM ℓ
  have hr := real_translated_lattice_quadrature n N C hscalar g δ t hδ hδ₁
  change ‖w‖ ≤ _
  calc
    ‖w‖ = ‖ℓ w‖ := by rw [hv, norm_norm]
    _ = ‖(δ ^ n) • (∑' z : Fin n → ℤ, g (t + δ • intVec n z)) - ∫ x, g x‖ :=
      congrArg norm (hread ℓ)
    _ ≤ C * δ ^ N * ∑ j ∈ Finset.range (N+n+1+1),
        ∫ x, ‖iteratedFDeriv ℝ j (g : GridSpace n → ℝ) x‖ := hr
    _ ≤ C * δ ^ N * ∑ j ∈ Finset.range (N+n+1+1),
        ∫ x, ‖iteratedFDeriv ℝ j (f : GridSpace n → B) x‖ := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun j _ => unitDual_jetIntegral_le f ℓ hℓ j))
        (mul_nonneg hC.le (pow_nonneg hδ.le N))

#print axioms exists_translated_lattice_quadrature_bound_banach

end CriticalEmbedding.Endpoint
