import CriticalEmbedding.Incidence.RegisteredShortKernel
import CriticalEmbedding.Incidence.BaselineDetectorElection
import CriticalEmbedding.Coefficients.Continuation.JointCoordinateElection

/-!
# Joint raw and detector projection on the true short kernel incidence

Normalize a short first-kernel vector on one of its own coordinate charts.
Its n material equations are regular in the original raw parameters. On
the same zero set one active detector coordinate solves its entire vector
of length m. A null projection to the joint raw/code space and Fubini
then put the code election after the common raw election. This avoids
assuming a parametrization of the baseline defect set.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.JointDetector

open Set Matrix MeasureTheory Manifold
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Incidence.DetectorElection
open scoped Classical BigOperators ContDiff Topology CriticalEmbedding.Coefficients.Continuation.AtlasParameterInstances

variable {p n q m k v : ℕ}

abbrev OtherCode (pivot : Fin q) (m : ℕ) := {i : Fin q // i ≠ pivot} → Fin m → ℝ

private theorem otherCode_finrank (pivot : Fin q) :
    Module.finrank ℝ (OtherCode pivot m) = (q-1)*m := by
  have hc : Fintype.card {i : Fin q // i ≠ pivot} = q-1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin q => i = pivot),Fintype.card_fin]
    simp
  simp [OtherCode,Module.finrank_pi_fintype,Module.finrank_fin_fun,hc]

/-- The weights include a single nonzero coordinate in the detector
equation. Store every other code vector as an unrestricted parameter. -/
def finishCode (pivot : Fin q) (g : Fin q → ℝ) (others : OtherCode pivot m) (i : Fin q) (a : Fin m) : ℝ :=
  if hi : i = pivot then -(∑ j, if hj : j = pivot then 0 else g j * others ⟨j,hj⟩ a) / g pivot
  else others ⟨i,hi⟩ a

def pack (V : Fin q → Fin m → ℝ) (j : Fin (q*m)) : ℝ := V (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem pack_rowCode (u : Fin (q*m) → ℝ) : pack (rowCode u) = u := by
  funext j
  exact congrArg u (finProdFinEquiv.apply_symm_apply j)

/-- Every actual code at which the detector equation vanishes is the
image of this explicit completion, including all signs of the weights. -/
theorem finishCode_recovers (pivot : Fin q) (g : Fin q → ℝ) (hg : g pivot ≠ 0)
    (V : Fin q → Fin m → ℝ) (hzero : ∀ a, ∑ j, g j * V j a = 0) :
    finishCode pivot g (fun i => V i.val) = V := by
  funext i a
  by_cases h : i = pivot
  · subst i
    simp only [finishCode,dif_pos rfl]
    let summand (j : Fin q) := g j * V j a
    have split (j : Fin q) : summand j = (if j = pivot then summand j else 0) +
        (if j = pivot then 0 else summand j) := by by_cases h : j = pivot <;> simp [h]
    have hz : (∑ j, summand j) = 0 := hzero a
    have hz' : (∑ j : Fin q, ((if j = pivot then summand j else 0) + (if j = pivot then 0 else summand j))) = 0 :=
      (Finset.sum_congr rfl (fun j _ => split j)).symm.trans hz
    rw [Finset.sum_add_distrib] at hz'
    have first : (∑ j : Fin q, if j = pivot then summand j else 0) = summand pivot := by simp
    rw [first] at hz'
    change -(∑ j, if j = pivot then 0 else summand j) / g pivot = V pivot a
    apply (div_eq_iff hg).mpr
    change g pivot*V pivot a + _ = 0 at hz'
    linarith [mul_comm (g pivot) (V pivot a)]
  · simp [finishCode,h]

private theorem jointCoordinates_smooth :
    ContDiff ℝ ∞ (jointParameterCoordinates p (q*m)) := by
  apply contDiff_pi.mpr
  intro i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i
  · have eq : (fun z : (Fin p → ℝ) × (Fin (q*m) → ℝ) =>
        jointParameterCoordinates p (q*m) z (finSumFinEquiv (Sum.inl i)))=(fun z => z.1 i) := by
      funext z
      exact jointParameterCoordinates_apply z.1 z.2 (Sum.inl i)
    rw [eq]
    fun_prop
  · have eq : (fun z : (Fin p → ℝ) × (Fin (q*m) → ℝ) =>
        jointParameterCoordinates p (q*m) z (finSumFinEquiv (Sum.inr i)))=(fun z => z.2 i) := by
      funext z
      exact jointParameterCoordinates_apply z.1 z.2 (Sum.inr i)
    rw [eq]
    fun_prop

section Local

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private abbrev Source (p : ℕ) (X : Type*) {k q : ℕ} (j : Fin k) (pivot : Fin q) (m : ℕ) :=
  (Fin p → ℝ) × X × PencilWitnessCoordinates j × OtherCode pivot m

private def basePoint (j : Fin k) (pivot : Fin q) :
    Source p X j pivot m →L[ℝ] (Fin p → ℝ) × X :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def detectorProjection (j : Fin k) (pivot : Fin q) (weight : (Fin p → ℝ) × X → Fin q → ℝ)
    (z : Source p X j pivot m) : Fin (p+q*m) → ℝ :=
  jointParameterCoordinates p (q*m) (z.1,pack (finishCode pivot (weight (basePoint j pivot z)) z.2.2.2))

private def firstEquation (j : Fin k) (pivot : Fin q) (read : (Fin p → ℝ) × X → RectBlock n k)
    (z : Source p X j pivot m) : Fin n → ℝ :=
  (Matrix.of (read (basePoint j pivot z))).mulVec (normalizedPencilCoefficients j z.2.2.1)

private theorem firstEquation_smooth (j : Fin k) (pivot : Fin q) (read : (Fin p → ℝ) × X → RectBlock n k)
    (U : Set ((Fin p → ℝ) × X)) (hr : ContDiffOn ℝ ∞ read U) :
    ContDiffOn ℝ ∞ (firstEquation (m := m) j pivot read) ((basePoint j pivot) ⁻¹' U) := by
  let π := basePoint (p := p) (X := X) (m := m) j pivot
  have hs := hr.comp π.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hu : ContDiff ℝ ∞ (fun z : Source p X j pivot m => normalizedPencilCoefficients j z.2.2.1) :=
    (contDiff_normalizedPencilCoefficients j).comp (by fun_prop)
  apply contDiffOn_pi.mpr
  intro a
  change ContDiffOn ℝ ∞ (fun x => ∑ l : Fin k, read (π x) a l * normalizedPencilCoefficients j x.2.2.1 l) (π ⁻¹' U)
  exact ContDiffOn.sum fun l _ => ((contDiffOn_pi.mp ((contDiffOn_pi.mp hs) a)) l).mul ((contDiff_pi.mp hu l).contDiffOn)

private theorem detectorProjection_smooth (j : Fin k) (pivot : Fin q) (weight : (Fin p → ℝ) × X → Fin q → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hg : ContDiffOn ℝ ∞ weight U) (hn : ∀ y ∈ U, weight y pivot ≠ 0) :
    ContDiffOn ℝ ∞ (detectorProjection (m := m) j pivot weight) ((basePoint j pivot) ⁻¹' U) := by
  let π := basePoint (p := p) (X := X) (m := m) j pivot
  let W := π ⁻¹' U
  have hs := hg.comp π.contDiff.contDiffOn (mapsTo_preimage _ _)
  have e (i : Fin q) (a : Fin m) : ContDiffOn ℝ ∞
      (fun z : Source p X j pivot m => finishCode pivot (weight (π z)) z.2.2.2 i a) W := by
    by_cases hi : i = pivot
    · simp only [finishCode,dif_pos hi]
      apply ContDiffOn.div _ ((contDiffOn_pi.mp hs) pivot) (fun z hz => hn _ hz)
      apply ContDiffOn.neg
      apply ContDiffOn.sum
      intro l _
      by_cases hl : l = pivot
      · simp only [dif_pos hl]
        exact contDiffOn_const
      · simp only [dif_neg hl]
        exact ((contDiffOn_pi.mp hs) l).mul (by fun_prop)
    · simp only [finishCode,dif_neg hi]
      fun_prop
  apply jointCoordinates_smooth.comp_contDiffOn
  refine contDiff_fst.contDiffOn.prodMk (contDiffOn_pi.mpr (fun l => ?_))
  exact e (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2

private theorem regularFirst (j : Fin k) (pivot : Fin q) (read : (Fin p → ℝ) × X → RectBlock n k)
    (z : Source p X j pivot m) (hs : DifferentiableAt ℝ (fun r => read (r,z.2.1)) z.1)
    (he : DifferentiableAt ℝ (firstEquation j pivot read) z)
    (hsub : Function.Surjective (fderiv ℝ (fun r => read (r,z.2.1)) z.1)) :
    Function.Surjective (fderiv ℝ (firstEquation j pivot read) z) := by
  let v := normalizedPencilCoefficients j z.2.2.1
  let N := kernelRead (n := n) v
  have hN : Function.Surjective N := kernelRead_surjective v j (by simp [v,normalizedPencilCoefficients])
  have fix := (he.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  have hg := (N.hasFDerivAt.comp z.1 hs.hasFDerivAt).fderiv
  have hh : (fun r => firstEquation j pivot read (r,z.2)) = (fun A => N A) ∘ (fun r => read (r,z.2.1)) := by
    funext r
    exact (kernelRead_apply _ _).symm
  change fderiv ℝ (fun r => firstEquation j pivot read (r,z.2)) z.1 = _ at fix
  rw [hh,hg] at fix
  intro out
  obtain ⟨raw,hraw⟩ := (hN.comp hsub) out
  exact ⟨(raw,0), (DFunLike.congr_fun fix raw).symm.trans hraw⟩

/-- For one short-column test and one active detector coordinate, the
joint parameter projection is null. The mark X may include the pulse;
the j−1 projective coordinates are charged exactly once. -/
theorem joint_bad_null (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (read : (Fin p → ℝ) × X → RectBlock n k) (hr : ContDiffOn ℝ ∞ read U)
    (hsub : ∀ z ∈ U, Function.Surjective (fderiv ℝ (fun r => read (r,z.2)) z.1))
    (weight : (Fin p → ℝ) × X → Fin q → ℝ) (hg : ContDiffOn ℝ ∞ weight U)
    (pivot : Fin q) (hfee : Module.finrank ℝ X + (k-1) < n+m) :
    volume (jointParameterCoordinates p (q*m) '' {z | ∃ x : X, (z.1,x) ∈ U ∧
      (Matrix.of (read (z.1,x))).rank < k ∧ weight (z.1,x) pivot ≠ 0 ∧
      ∀ a : Fin m, ∑ i : Fin q, weight (z.1,x) i * rowCode z.2 i a = 0}) = 0 := by
  classical
  let live := U ∩ (fun z => weight z pivot) ⁻¹' {0}ᶜ
  have hopen : IsOpen live :=
    ((contDiffOn_pi.mp hg pivot).continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl)
  have hinc : live ⊆ U := inter_subset_left
  have hn (z) (hz : z ∈ live) : weight z pivot ≠ 0 := hz.2
  let W (j : Fin k) := (basePoint (p := p) (X := X) (m := m) j pivot) ⁻¹' live
  let F (j : Fin k) := firstEquation (m := m) j pivot read
  let out (j : Fin k) := detectorProjection (m := m) j pivot weight
  let Z (j : Fin k) := W j ∩ (F j) ⁻¹' {0}
  have hz (j : Fin k) : volume (out j '' Z j) = 0 := by
    have hW : IsOpen (W j) := hopen.preimage (basePoint j pivot).continuous
    have hF := firstEquation_smooth (m := m) j pivot read live (hr.mono hinc)
    have hproj := detectorProjection_smooth (m := m) j pivot weight live (hg.mono hinc) hn
    apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume (Z j) (out j)
    intro z hZ
    have hbase : (z.1,z.2.1) ∈ U := hinc hZ.1
    have hread := (hr.contDiffAt (hU.mem_nhds hbase)).differentiableAt (by simp)
    have hslice : DifferentiableAt ℝ (fun t => read (t,z.2.1)) z.1 :=
      DifferentiableAt.comp (g := read) (f := fun t => (t,z.2.1)) z.1 hread
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2.1).differentiableAt
    have hsur := regularFirst j pivot read z hslice
      ((hF.contDiffAt (hW.mem_nhds hZ.1)).differentiableAt (by simp)) (hsub _ hbase)
    have hdim : Module.finrank ℝ (Source p X j pivot m) <
        p+q*m + Module.finrank ℝ (LinearMap.range (fderiv ℝ (F j) z).toLinearMap) := by
      rw [LinearMap.range_eq_top.mpr hsur,finrank_top]
      simp only [Source,Module.finrank_prod,Module.finrank_fin_fun,pencilWitnessCoordinates_finrank,otherCode_finrank]
      have hq : 0 < q := by have := pivot.isLt; omega
      have hm : (q-1)*m+m = q*m := by rw [← Nat.succ_mul,show (q-1).succ = q by omega]
      omega
    obtain ⟨N,hN,hzN,_,hnull⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      hW hF hproj hZ.1 hZ.2 hdim
    refine ⟨N,hN,hzN,measure_mono_null ?_ hnull⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,⟨hy.2,hy.1.2⟩,rfl⟩
  apply measure_mono_null (t := ⋃ j, out j '' Z j) _ (measure_iUnion_null hz)
  rintro _ ⟨⟨r,d⟩,⟨x,hx,hdef,hactive,hfailed⟩,rfl⟩
  obtain ⟨j,v,hv⟩ := deficientColumns_have_kernelChart _ hdef
  let V := rowCode d
  let z : Source p X j pivot m := (r,x,v,fun i => V i.val)
  have hzW : z ∈ W j := ⟨hx,hactive⟩
  refine mem_iUnion.mpr ⟨j,⟨z,⟨hzW,hv⟩,?_⟩⟩
  change jointParameterCoordinates p (q*m) (r,pack (finishCode pivot (weight (r,x)) (fun i => V i.val))) = _
  rw [finishCode_recovers pivot _ hactive V hfailed,pack_rowCode]

end Local

section Baseline

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem smooth_finite_product {Y J : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set Y) (f : J → Y → ℝ) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U) (S : Finset J) :
    ContDiffOn ℝ ∞ (fun z => ∏ j ∈ S, f j z) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Y => (1:ℝ)) U)
  | insert j S hj ih => simpa [Finset.prod_insert,hj] using (hf j).mul ih

private theorem smooth_det {Y J : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype J] [DecidableEq J]
    (U : Set Y) (A : Y → Matrix J J ℝ) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) U) :
    ContDiffOn ℝ ∞ (fun z => (A z).det) U := by
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (smooth_finite_product U (fun i z => A z (σ i) i) (fun i => hA (σ i) i) Finset.univ)

/-- The single-pivot representative of the actual baseline relation
varies smoothly with both raw and marked material variables throughout
their open chart, including points outside the defect. -/
theorem smooth_probe_on {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (U : Set Y)
    (rows : Y → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hrows : ∀ j a b, ContDiffOn ℝ ∞ (fun z => rows z j a b) U) (pivot i : Fin q) :
    ContDiffOn ℝ ∞ (fun z => probeRepresentative (rows z) pivot i) U := by
  have B (s : (Fin n × Fin n) ⊕ Unit) (j : Fin q) :
      ContDiffOn ℝ ∞ (fun z => probeMatrix (rows z) pivot s j) U := by
    rcases s with ⟨a,b⟩ | ⟨⟩
    · exact hrows j a b
    · exact contDiffOn_const
  have H (a b : Fin q) : ContDiffOn ℝ ∞ (fun z => probeGram (rows z) pivot a b) U := by
    change ContDiffOn ℝ ∞ (fun z => ∑ s, probeMatrix (rows z) pivot s a * probeMatrix (rows z) pivot s b) U
    exact ContDiffOn.sum fun s _ => (B s a).mul (B s b)
  change ContDiffOn ℝ ∞ (fun z => (probeGram (rows z) pivot).adjugate i pivot) U
  simp_rw [Matrix.adjugate_apply]
  apply smooth_det
  intro a b
  by_cases h : a = pivot
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simpa only [Matrix.updateRow_ne h] using H a b

/-- The coefficients of the one active bank's true detector equation.
The new pulse factor enters with the denominator used by the baseline
relation, and every active site on a given physical name shares its code. -/
def trueWeight {Y : Type*} (rows : Y → Fin q → Matrix (Fin n) (Fin n) ℝ) (receiver : Fin q → Fin 2)
    (D amp : Y → Fin q → ℝ) (p : Fin q) (z : Y) (i : Fin q) : ℝ :=
  if receiver i = receiver p then probeRepresentative (rows z) p i * (amp z i / D z i) else 0

private theorem actual_weight_zero {Y : Type*} (rows : Y → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (receiver : Fin q → Fin 2) (D amp : Y → Fin q → ℝ) (p : Fin q) (z : Y)
    (d : Fin (q*m) → ℝ) (w : Fin q → ℝ) (c : ℝ) (rep : probeRepresentative (rows z) p = c • w)
    (fail : aggregate receiver (D z) (amp z) (rowCode d) w (receiver p) = 0) :
    ∀ a, ∑ i, trueWeight rows receiver D amp p z i * rowCode d i a = 0 := by
  intro a
  have ha : ∑ i, (if receiver i = receiver p then (w i * amp z i / D z i) * rowCode d i a else 0) = 0 := by
    have hs := congrFun fail a
    unfold aggregate at hs
    rw [Finset.sum_apply] at hs
    calc
      _ = ∑ i, (if receiver i = receiver p then (w i * amp z i / D z i) • rowCode d i else 0) a := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : receiver i = receiver p <;> simp [h,Pi.smul_apply,smul_eq_mul]
      _ = 0 := hs
  have multerm (i : Fin q) : trueWeight rows receiver D amp p z i * rowCode d i a =
      c * (if receiver i = receiver p then (w i * amp z i / D z i) * rowCode d i a else 0) := by
    by_cases h : receiver i = receiver p <;> simp [trueWeight,rep,h,div_eq_mul_inv] <;> ring
  simp_rw [multerm]
  rw [← Finset.mul_sum,ha,mul_zero]

/-- One genuine dependent short sublist suffices to pay the detector
code projection. The baseline relation may be chosen after both the
material chart and candidate site amplitudes have been observed. -/
theorem baseline_short_list_null (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (read : (Fin p → ℝ) × X → RectBlock n k) (hr : ContDiffOn ℝ ∞ read U)
    (hsub : ∀ z ∈ U, Function.Surjective (fderiv ℝ (fun r => read (r,z.2)) z.1))
    (rows : (Fin p → ℝ) × X → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hrows : ∀ i a b, ContDiffOn ℝ ∞ (fun z => rows z i a b) U) (receiver : Fin q → Fin 2)
    (D amp : (Fin p → ℝ) × X → Fin q → ℝ) (hgain : ∀ i, ContDiffOn ℝ ∞ (fun z => amp z i/D z i) U)
    (hfee : Module.finrank ℝ X + (k-1) < n+m) :
    volume (jointParameterCoordinates p (q*m) '' {z | ∃ x : X, (z.1,x) ∈ U ∧
      (Matrix.of (read (z.1,x))).rank < k ∧ BaselineCorankAtMostOne (rows (z.1,x)) ∧
      (∀ i, 0 < D (z.1,x) i) ∧ ∃ w, combination (rows (z.1,x)) w = 0 ∧
      (∃ i, w i * amp (z.1,x) i ≠ 0) ∧ ∀ a, aggregate receiver (D (z.1,x)) (amp (z.1,x)) (rowCode z.2) w a = 0}) = 0 := by
  let weight := trueWeight rows receiver D amp
  let bad (i : Fin q) := jointParameterCoordinates p (q*m) '' {z | ∃ x : X, (z.1,x) ∈ U ∧
    (Matrix.of (read (z.1,x))).rank < k ∧ weight i (z.1,x) i ≠ 0 ∧
      ∀ a : Fin m, ∑ j, weight i (z.1,x) j * rowCode z.2 j a = 0}
  have hreg (i : Fin q) : ContDiffOn ℝ ∞ (weight i) U := by
    apply contDiffOn_pi.mpr
    intro j
    by_cases h : receiver j = receiver i
    · simpa [weight,trueWeight,h] using (smooth_probe_on U rows hrows i j).mul (hgain j)
    · simp only [weight,trueWeight,if_neg h]
      exact contDiffOn_const
  have hz (i : Fin q) : volume (bad i) = 0 := joint_bad_null U hU read hr hsub (weight i) (hreg i) i hfee
  apply measure_mono_null (t := ⋃ i, bad i) _ (measure_iUnion_null hz)
  rintro _ ⟨⟨r,d⟩,⟨x,hx,hs,hco,hD,w,hw,⟨i,hi⟩,hf⟩,rfl⟩
  have hwi := left_ne_zero_of_mul hi
  have hz := right_ne_zero_of_mul hi
  obtain ⟨c,hc,rep⟩ := exists_nonzero_probe_scale hco i w hwi hw
  have hactive : weight i (r,x) i ≠ 0 := by
    simp only [weight,trueWeight,if_pos rfl,rep,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero hc hwi) (div_ne_zero hz (hD i).ne')
  refine mem_iUnion.mpr ⟨i,⟨(r,d),⟨x,hx,hs,hactive,?_⟩,rfl⟩⟩
  exact actual_weight_zero rows receiver D amp i (r,x) d w c rep (hf _)

/-- This condition records just the actual short-list smoothness and
submersions on the tested material chart. Lists are indexed by injections
to rule out repeats. -/
def ShortListRegular (U : Set ((Fin p → ℝ) × X)) (P : (Fin p → ℝ) × X → RectBlock n v) (K : ℕ) : Prop :=
  ContDiffOn ℝ ∞ P U ∧ ∀ s ≤ K, ∀ i : Fin s ↪ Fin v, ∀ z ∈ U,
    Function.Surjective (fderiv ℝ (fun r => selectedComplementColumns i (P (r,z.2))) z.1)

/-- A rank-at-most-two nonzero sparse material baseline null supplies its
own deficient columns on at most 2(Δ+1) true elementary names. These
columns are enumerated on the fly, so the actual defect cover is proved
without assumed low-dimensional host charts. -/
theorem baseline_sparse_joint_null (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (P : (Fin p → ℝ) × X → RectBlock n v) (K Δ : ℕ) (hP : ShortListRegular U P K)
    (hK : 2*(Δ+1) ≤ K) (stars : Fin v → Finset (Fin v)) (hdegree : ∀ i, (stars i).card ≤ Δ+1)
    (rows : (Fin p → ℝ) × X → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hrows : ∀ i a b, ContDiffOn ℝ ∞ (fun z => rows z i a b) U) (receiver : Fin q → Fin 2)
    (D amp : (Fin p → ℝ) × X → Fin q → ℝ) (hgain : ∀ i, ContDiffOn ℝ ∞ (fun z => amp z i/D z i) U)
    (hfee : Module.finrank ℝ X + (K-1) < n+m) :
    volume (jointParameterCoordinates p (q*m) '' {z | ∃ x : X, (z.1,x) ∈ U ∧
      (∃ B : Matrix (Fin v) (Fin v) ℝ, B.IsSymm ∧ B ≠ 0 ∧ B.rank ≤ 2 ∧ (∀ i j, j ∉ stars i → B i j = 0) ∧
        Matrix.of (P (z.1,x))*B*(Matrix.of (P (z.1,x))).transpose = 0) ∧
      BaselineCorankAtMostOne (rows (z.1,x)) ∧ (∀ i, 0 < D (z.1,x) i) ∧
      ∃ w, combination (rows (z.1,x)) w = 0 ∧ (∃ i, w i*amp (z.1,x) i ≠ 0) ∧
        ∀ a, aggregate receiver (D (z.1,x)) (amp (z.1,x)) (rowCode z.2) w a = 0}) = 0 := by
  classical
  let bad (s : Fin (K+1)) (i : Fin s.val ↪ Fin v) :=
    jointParameterCoordinates p (q*m) '' {z | ∃ x : X, (z.1,x) ∈ U ∧
      (Matrix.of (selectedComplementColumns i (P (z.1,x)))).rank < s.val ∧ BaselineCorankAtMostOne (rows (z.1,x)) ∧
      (∀ j, 0 < D (z.1,x) j) ∧ ∃ w, combination (rows (z.1,x)) w = 0 ∧
        (∃ j, w j*amp (z.1,x) j ≠ 0) ∧ ∀ a, aggregate receiver (D (z.1,x)) (amp (z.1,x)) (rowCode z.2) w a = 0}
  have hz (s : Fin (K+1)) (i : Fin s.val ↪ Fin v) : volume (bad s i) = 0 :=
    baseline_short_list_null U hU _ ((selectedComplementColumns i).contDiff.comp_contDiffOn hP.1)
      (hP.2 s.val (by omega) i) rows hrows receiver D amp hgain (by have := s.isLt; omega)
  apply measure_mono_null (t := ⋃ s, ⋃ i, bad s i) _ (measure_iUnion_null fun s => measure_iUnion_null (hz s))
  rintro _ ⟨⟨r,d⟩,⟨x,hx,⟨B,hB,hne,hr,hs,hzero⟩,hco,hD,w,hw,hi,hfail⟩,rfl⟩
  obtain ⟨hcard,hdef⟩ := lowSparseGram_forces_dependentSublist stars Δ hdegree (Matrix.of (P (r,x))) B hB hne hr hs hzero
  let S := Phase1Check.nonzeroColumns B
  let s : Fin (K+1) := ⟨S.card,by change S.card ≤ 2*(Δ+1) at hcard; omega⟩
  let e : Fin s.val ≃ S := Fintype.equivOfCardEq (by simp [s])
  let i := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let T := (Matrix.of (P (r,x))).submatrix id (Subtype.val : S → Fin v)
  have hren : (Matrix.of (selectedComplementColumns i (P (r,x)))).rank = T.rank := T.rank_submatrix (Equiv.refl _) e
  refine mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨i,⟨(r,d),⟨x,hx,?_,hco,hD,w,hw,hi,hfail⟩,rfl⟩⟩⟩
  rw [hren]
  exact hdef

end Baseline

section ActualShortWitness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A genuinely dependent sublist of the prescribed length. Unlike the
larger pivot-star bound in the sparse rank calculation, this length is
the exact small budget charged against the subsequent detector dimension. -/
def ShortWitness (K : ℕ) (P : RectBlock n v) : Prop :=
  ∃ (s : Fin (K+1)) (i : Fin s.val ↪ Fin v), (Matrix.of (selectedComplementColumns i P)).rank < s.val

/-- Fubini restores the geometric election order: for almost every raw
field and then almost every detector, the true relation is detected at
every covered point. The short witness can be chosen at the actual defect
point and the site amplitudes can come from one fitted candidate layout. -/
theorem ae_ae_detects_short_witness (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (P : (Fin p → ℝ) × X → RectBlock n v) (K : ℕ) (hP : ShortListRegular U P K)
    (rows : (Fin p → ℝ) × X → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hrows : ∀ i a b, ContDiffOn ℝ ∞ (fun z => rows z i a b) U) (receiver : Fin q → Fin 2)
    (D amp : (Fin p → ℝ) × X → Fin q → ℝ) (hgain : ∀ i, ContDiffOn ℝ ∞ (fun z => amp z i/D z i) U)
    (hfee : Module.finrank ℝ X + (K-1) < n+m) :
    ∀ᵐ r ∂(volume : Measure (Fin p → ℝ)), ∀ᵐ d ∂(volume : Measure (Fin (q*m) → ℝ)), ∀ x, (r,x) ∈ U →
      BaselineCorankAtMostOne (rows (r,x)) → (∀ i, 0 < D (r,x) i) →
      (∀ w, w ≠ 0 → combination (rows (r,x)) w = 0 → ShortWitness K (P (r,x)) ∧ ∃ i, w i*amp (r,x) i ≠ 0) →
      DetectsRelations (rows (r,x)) receiver (D (r,x)) (amp (r,x)) (rowCode d) := by
  classical
  let bad (s : Fin (K+1)) (i : Fin s.val ↪ Fin v) :=
    jointParameterCoordinates p (q*m) '' {z | ∃ x : X, (z.1,x) ∈ U ∧
      (Matrix.of (selectedComplementColumns i (P (z.1,x)))).rank < s.val ∧ BaselineCorankAtMostOne (rows (z.1,x)) ∧
      (∀ j, 0 < D (z.1,x) j) ∧ ∃ w, combination (rows (z.1,x)) w = 0 ∧ (∃ j, w j*amp (z.1,x) j ≠ 0) ∧
        ∀ a, aggregate receiver (D (z.1,x)) (amp (z.1,x)) (rowCode z.2) w a = 0}
  have hz (s : Fin (K+1)) (i : Fin s.val ↪ Fin v) : volume (bad s i) = 0 :=
    baseline_short_list_null U hU _ ((selectedComplementColumns i).contDiff.comp_contDiffOn hP.1)
      (hP.2 s.val (by omega) i) rows hrows receiver D amp hgain (by have := s.isLt; omega)
  have hnull := measure_iUnion_null fun s => measure_iUnion_null (hz s)
  have hjoint := (measurePreserving_jointParameterCoordinates p (q*m)).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp hnull)
  have slices := Measure.ae_ae_of_ae_prod (p := fun z =>
    jointParameterCoordinates p (q*m) z ∉ ⋃ s, ⋃ i, bad s i) hjoint
  filter_upwards [slices] with r hr
  filter_upwards [hr] with d hgood
  intro x hx hcorank hpos hlive
  refine ⟨hpos,?_⟩
  intro w hne hw
  by_contra! hnone
  obtain ⟨⟨s,i,hfirst⟩,hactive⟩ := hlive w hne hw
  exact hgood (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨i,
    ⟨(r,d),⟨x,hx,hfirst,hcorank,hpos,w,hw,hactive,hnone⟩,rfl⟩⟩⟩)

end ActualShortWitness

section Registered

variable {O A B L R U J E H M N : Type*} [Fintype O] [Fintype A] [Fintype B] [Fintype L]
  [Fintype R] [Fintype U] [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Evaluate the same true registered elementary frame at the marked
material point. The additional mark is one pulse coordinate throughout;
it costs one dimension and has no effect on the short-column submersion. -/
theorem ae_ae_detects_registered_baseline {K : ℕ} (w : RegisterCells O U A L B R → ℝ)
    (hw : RegisteredShort.SmallRegisterRanks (J := J) K w)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (e : Fin v ≃ RegisteredNames O A B J)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N) (c : M)
    (V : Set ((Fin p → ℝ) × E × ℝ)) (hV : IsOpen V) (hc : ∀ z ∈ V, z.2.1 ∈ (extChartAt I c).target)
    (rows : (Fin p → ℝ) × E × ℝ → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (hrows : ∀ j a b, ContDiffOn ℝ ∞ (fun z => rows z j a b) V) (receiver : Fin q → Fin 2)
    (D amp : (Fin p → ℝ) × E × ℝ → Fin q → ℝ) (hg : ∀ j, ContDiffOn ℝ ∞ (fun z => amp z j/D z j) V)
    (hK : 0 < K) (hfee : K < m) :
    let F := affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c e oL oR w
    ∀ᵐ r ∂(volume : Measure (Fin p → ℝ)), ∀ᵐ d ∂(volume : Measure (Fin (q*m) → ℝ)), ∀ x, (r,x) ∈ V →
      BaselineCorankAtMostOne (rows (r,x)) → (∀ j, 0 < D (r,x) j) →
      (∀ t, t ≠ 0 → combination (rows (r,x)) t = 0 →
        ShortWitness K (F (r,x.1)) ∧ ∃ i, t i * amp (r,x) i ≠ 0) →
      DetectsRelations (rows (r,x)) receiver (D (r,x)) (amp (r,x)) (rowCode d) := by
  intro F
  let π := fun z : (Fin p → ℝ) × E × ℝ => (z.1,z.2.1)
  have hreg := RegisteredShort.affine_short_lists_regular w hw oL oR e atlas coords f₀ hf b names c
  have hp : ShortListRegular V (F ∘ π) K := by
    refine ⟨hreg.1.comp (show ContDiff ℝ ∞ π by dsimp [π]; fun_prop).contDiffOn (fun z hz => ⟨mem_univ _,hc z hz⟩),?_⟩
    intro s hs i z hz
    exact hreg.2 s hs i (z.1,z.2.1) ⟨mem_univ _,hc z hz⟩
  apply ae_ae_detects_short_witness V hV _ K hp rows hrows receiver D amp hg
  have hdim : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  rw [Module.finrank_prod,hdim,Module.finrank_self]
  omega

end Registered

end CriticalEmbedding.Incidence.JointDetector
