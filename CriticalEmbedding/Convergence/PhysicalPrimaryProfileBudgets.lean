import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary

/-! Spatial derivative prices of the *positions* with their full
quadratic chirp. The menu of coefficients, its width interval, the
parameter set and the normalized cutoff are fixed before the damping
radius, the material point and the finite moment rule are chosen. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "T₀" => ((ℝ × P) × X)
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
local notation "Pos" => {d : ℝ // 0 < d}
local notation "oneWidth" => (⟨1,one_pos⟩ : Pos)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000

/-- Differentiating only the offset variable remains jointly smooth in
the material mark and the offset. -/
theorem primary_spatialJet_joint {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A × X → B} (regular : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (fun t : A × X ↦ iteratedFDeriv ℝ k (fun y ↦ f (t.1,y)) t.2) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ X B).symm.toContinuousLinearEquiv.contDiff.comp regular
  | succ k ih =>
    let g := fun (t : A × X) (y : X) ↦ iteratedFDeriv ℝ k (fun z ↦ f (t.1,z)) y
    have joint : ContDiff ℝ ∞ (Function.uncurry g) := ih.comp
      (show ContDiff ℝ ∞ (fun t : (A × X) × X ↦ (t.1.1,t.2)) by fun_prop)
    have partialD : ContDiff ℝ ∞ (fun t : A × X ↦ fderiv ℝ (g t) t.2) := joint.fderiv contDiff_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ X) B).symm.toContinuousLinearEquiv.contDiff.comp partialD

/-- A single early constant controls every permitted section of a
jointly smooth family. Its sampling set may subsequently shrink. -/
theorem exists_primary_section_jet_price {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A × X → B) (regular : ContDiff ℝ ∞ f)
    (K : Set A) (compactK : IsCompact K) (S : Set X) (compactS : IsCompact S) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ p ∈ K, ∀ Z ⊆ S, ForcingJet N oneWidth univ Z (fun y ↦ f (p,y)) C := by
  obtain ⟨C,hC,prices⟩ := exists_normalized_profile_fee (fun p y ↦ f (p,y)) (K ×ˢ S)
    (compactK.prod compactS) N (fun k _ ↦ (primary_spatialJet_joint regular k).continuous.continuousOn)
  refine ⟨⟨C,hC.le⟩,?_⟩
  intro p hp Z inside
  have sm : ContDiff ℝ ∞ (fun y ↦ f (p,y)) := regular.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),hC.le,?_⟩
  intro k hk y hy
  simpa only [one_pow,one_mul] using! prices p y ⟨hp,inside hy⟩ k hk

/-- Keep a common price for a finite collection of actual sections.
The bound is obtained from the fixed parameter set, with no choice of
a later material mark or a packet width in the constant. -/
theorem exists_primary_finite_section_prices {J A B : Type*} [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : J → A × X → B) (regular : ∀ j, ContDiff ℝ ∞ (f j))
    (K : Set A) (compactK : IsCompact K) (S : Set X) (compactS : IsCompact S) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ j p, p ∈ K → ∀ Z ⊆ S, ForcingJet N oneWidth univ Z (fun y ↦ f j (p,y)) C := by
  classical
  choose c raw using (fun j ↦ exists_primary_section_jet_price (f j) (regular j) K compactK S compactS N)
  refine ⟨∑ j,c j,?_⟩
  intro j p hp Z hZ
  apply (raw j p hp Z hZ).increase
  exact_mod_cast Finset.single_le_sum (f := c) (fun j _ ↦ (show (0:ℝ≥0) ≤ c j from zero_le)) (Finset.mem_univ j)

/-- Real and imaginary parts of the *same* damped quadratic transport.
Their two coefficient rows are neither separated in the source nor
replaced by a bound for their Hermitian self-pair. -/
def primaryChirpedTerm {J : Type*} (q h : T₀ → Form) (r s : J → T₀ → Y)
    (im : Bool) (j : J) (t : T₀) : Y :=
  GaussianPrimary.chirpedPiece im (q t) (h t) (r j t) (s j t) t.2

theorem primaryChirpedTerm_regular {J : Type*} (q h : T₀ → Form) (r s : J → T₀ → Y)
    (hq : ContDiff ℝ ∞ q) (hh : ContDiff ℝ ∞ h) (hr : ∀ j, ContDiff ℝ ∞ (r j)) (hs : ∀ j, ContDiff ℝ ∞ (s j))
    (im : Bool) (j : J) : ContDiff ℝ ∞ (primaryChirpedTerm q h r s im j) :=
  GaussianPrimary.chirpedPiece_smooth im q h (r j) (s j) hq hh (hr j) (hs j)

/-- Choose all three normalized prices directly from the original
compact menu of C's finite Gaussian amplitudes. The cutoff support is
fixed before the width and the marked material parameter. -/
theorem exists_primary_chirped_menu_prices {J : Type*} [Fintype J]
    (q h : T₀ → Form) (r s : J → T₀ → Y) (χ : X → ℝ)
    (hq : ContDiff ℝ ∞ q) (hh : ContDiff ℝ ∞ h) (hr : ∀ j, ContDiff ℝ ∞ (r j)) (hs : ∀ j, ContDiff ℝ ∞ (s j))
    (hχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ) (K : Set P) (compactK : IsCompact K)
    (cap : ℝ) (N : ℕ) :
    ∃ gauss cut coeff : ℝ≥0,
      ∀ d ∈ Icc (-cap) cap, ∀ p ∈ K, ∀ Z ⊆ tsupport χ,
        ForcingJet N oneWidth univ Z GaussianPrimary.envelope gauss ∧
        ForcingJet N oneWidth univ Z χ cut ∧
        ∀ im j, ForcingJet N oneWidth univ Z (fun y ↦ primaryChirpedTerm q h r s im j ((d,p),y)) coeff := by
  classical
  let S := tsupport χ
  have basic (f : X → ℝ) (reg : ContDiff ℝ ∞ f) : ∃ C : ℝ≥0, ∀ Z ⊆ S, ForcingJet N oneWidth univ Z f C := by
    obtain ⟨C,raw⟩ := exists_primary_section_jet_price (fun t : ℝ × X ↦ f t.2) (reg.comp contDiff_snd)
      ({0}:Set ℝ) isCompact_singleton S compactχ N
    exact ⟨C,raw 0 (by simp)⟩
  obtain ⟨cg,rawg⟩ := basic _ GaussianPrimary.envelope_smooth
  obtain ⟨cc,rawc⟩ := basic _ hχ
  let terms := fun v : Bool × J ↦ primaryChirpedTerm q h r s v.1 v.2
  obtain ⟨ct,rawt⟩ := exists_primary_finite_section_prices terms
    (fun v ↦ primaryChirpedTerm_regular q h r s hq hh hr hs v.1 v.2)
    (Icc (-cap) cap ×ˢ K) (isCompact_Icc.prod compactK) S compactχ N
  exact ⟨cg,cc,ct,fun d hd p hp Z hZ ↦ ⟨rawg Z hZ,rawc Z hZ,fun im j ↦ rawt (im,j) (d,p) ⟨hd,hp⟩ Z hZ⟩⟩

/-- At spatial scale b≤1 the bounded coefficient sections of C's
fixed menu satisfy the stipulated b^{-grade} allowance. This theorem
uses the *unscaled* smooth C coefficients that extend across d=0. -/
theorem primary_unscaled_term_buffer {N : ℕ} {Z : Set X} {g : X → Y} {C : ℝ≥0}
    (jet : ForcingJet N oneWidth univ Z g C) (b : Pos) (small : (b:ℝ) ≤ 1) (k : ℕ) :
    ForcingJet N oneWidth univ Z g ((b:ℝ)⁻¹^k*C) := by
  have one : 1 ≤ (b:ℝ)⁻¹ := (one_le_inv₀ b.property).2 small
  exact jet.increase (le_mul_of_one_le_left C.2 (one_le_pow₀ one))

/-- If the material coefficient is defined with its actual homogeneous
buffer factor, its cost follows by scalar multiplication of the normalized
section. The inverse power is retained until d^grade pays for it. -/
def primaryBufferTerm {J : Type*} (grade : J → ℕ) (b : Pos) (f : J → T₀ → Y) (j : J) (t : T₀) : Y :=
  (b:ℝ)⁻¹^(grade j) • f j t

theorem primaryBufferTerm_paid {J : Type*} (grade : J → ℕ) (b : Pos) (f : J → T₀ → Y)
    (j : J) (d : ℝ) (p : P) (Z : Set X) (N : ℕ) (C : ℝ≥0)
    (raw : ForcingJet N oneWidth univ Z (fun y ↦ f j ((d,p),y)) C) :
    ForcingJet N oneWidth univ Z (fun y ↦ primaryBufferTerm grade b f j ((d,p),y)) ((b:ℝ)⁻¹^(grade j)*C) := by
  simpa only [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr b.property.le) _)] using!
    ForcingJet.scale isOpen_univ (subset_univ Z) ((b:ℝ)⁻¹^(grade j)) raw

/-- The real and imaginary chirped terms are homogeneous together.
Moving a *common real* coefficient factor through the chirp preserves
the true damping and both branches of the rotation. -/
theorem chirpedPiece_common_scale (im : Bool) (q h : Form) (a b : Y) (u : ℝ) (y : X) :
    GaussianPrimary.chirpedPiece im q h (u • a) (u • b) y =
      u • GaussianPrimary.chirpedPiece im q h a b y := by
  cases im <;> simp only [GaussianPrimary.chirpedPiece,Bool.false_eq_true,if_false,if_true,
    smul_add,smul_sub,smul_smul] <;> module

/-- The affine frequency may be read from the same compact material
menu, once for all later selected nodes. -/
theorem exists_primary_frequency_price (ξ : P → StrongDual ℝ X) (K : Set P) (compactK : IsCompact K)
    (regular : ContinuousOn ξ K) : ∃ C : ℝ≥0, ∀ p ∈ K, ‖ξ p‖ ≤ C := by
  obtain ⟨c,paid⟩ := compactK.exists_bound_of_continuousOn (f := fun p ↦ ‖ξ p‖) regular.norm
  refine ⟨⟨|c|,abs_nonneg _⟩,fun p hp ↦ ?_⟩
  have bd := paid p hp
  simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using! bd.trans (le_abs_self c)

/-- A finite material menu specifies the original Gaussian-primary
coefficient maps, independently of a late mark, chart or width. The
compact set is the material parameter menu. The normalized cutoff
has its own fixed compact support. -/
structure PrimaryChirpedMenu (J P : Type*) [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] (n : ℕ) where
  grade : J → ℕ
  cutoff : E n → ℝ
  smoothCutoff : ContDiff ℝ ∞ cutoff
  compactCutoff : HasCompactSupport cutoff
  damping : (ℝ × P) × E n → E n →L[ℝ] E n →L[ℝ] ℝ
  chirp : (ℝ × P) × E n → E n →L[ℝ] E n →L[ℝ] ℝ
  smoothDamping : ContDiff ℝ ∞ damping
  smoothChirp : ContDiff ℝ ∞ chirp
  cosine : J → (ℝ × P) × E n → E (criticalDim n)
  sine : J → (ℝ × P) × E n → E (criticalDim n)
  smoothCosine : ∀ j, ContDiff ℝ ∞ (cosine j)
  smoothSine : ∀ j, ContDiff ℝ ∞ (sine j)
  parameters : Set P
  compactParameters : IsCompact parameters
  widthCap : ℝ

namespace PrimaryChirpedMenu
variable {J : Type*} [Fintype J] (A : PrimaryChirpedMenu J P n)
abbrev term (im : Bool) := primaryChirpedTerm A.damping A.chirp A.cosine A.sine im
abbrev kernelWidth := Icc (-A.widthCap) A.widthCap

private theorem purchase (N : ℕ) :
    ∃ gauss cut coeff : ℝ≥0, ∀ d ∈ A.kernelWidth, ∀ p ∈ A.parameters, ∀ Z ⊆ tsupport A.cutoff,
      ForcingJet N oneWidth univ Z GaussianPrimary.envelope gauss ∧ ForcingJet N oneWidth univ Z A.cutoff cut ∧
      ∀ im j, ForcingJet N oneWidth univ Z (fun y ↦ A.term im j ((d,p),y)) coeff :=
  exists_primary_chirped_menu_prices A.damping A.chirp A.cosine A.sine A.cutoff A.smoothDamping A.smoothChirp
    A.smoothCosine A.smoothSine A.smoothCutoff A.compactCutoff A.parameters A.compactParameters A.widthCap N

def gaussianPrice (N : ℕ) : ℝ≥0 := (A.purchase N).choose
def cutoffPrice (N : ℕ) : ℝ≥0 := (A.purchase N).choose_spec.choose
def coefficientPrice (N : ℕ) : ℝ≥0 := (A.purchase N).choose_spec.choose_spec.choose

theorem purchased (N : ℕ) (d : ℝ) (hd : d ∈ A.kernelWidth) (p : P) (hp : p ∈ A.parameters)
    (Z : Set X) (hZ : Z ⊆ tsupport A.cutoff) :
    ForcingJet N oneWidth univ Z GaussianPrimary.envelope (A.gaussianPrice N) ∧
      ForcingJet N oneWidth univ Z A.cutoff (A.cutoffPrice N) ∧
      ∀ im j, ForcingJet N oneWidth univ Z (fun y ↦ A.term im j ((d,p),y)) (A.coefficientPrice N) :=
  (A.purchase N).choose_spec.choose_spec.choose_spec d hd p hp Z hZ

/-- The grade-j original coefficient is read before the physical
cutoff is applied. The linear factor t is the actual amplitude ratio
d/b for normalized b-dependent coefficients, or simply d for the
original unscaled smooth coefficients of C's menu. -/
def sum (t d : ℝ) (p : P) (im : Bool) (y : X) : Y :=
  ∑ j, t^(A.grade j) • A.term im j ((d,p),y)

theorem sum_smooth (t d : ℝ) (p : P) (im : Bool) : ContDiff ℝ ∞ (A.sum t d p im) := by
  apply ContDiff.sum
  intro j _
  exact ((primaryChirpedTerm_regular A.damping A.chirp A.cosine A.sine A.smoothDamping A.smoothChirp
    A.smoothCosine A.smoothSine im j).comp (contDiff_const.prodMk contDiff_id)).const_smul _

/-- Match the normalized formula to the C finite amplitude, before
taking spatial derivatives. The same b multiplies the two unrotated
coefficients. The real phase and the damping form are unchanged. -/
theorem sum_buffer_identity (d b : Pos) (p : P) (im : Bool) (y : X) :
    A.cutoff y • A.sum ((d:ℝ)/b) d p im y =
    GaussianPrimary.finiteAmplitude A.cutoff A.grade
      (primaryChirpedTerm A.damping A.chirp (primaryBufferTerm A.grade b A.cosine)
        (primaryBufferTerm A.grade b A.sine) im) (((d:ℝ),p),y) := by
  apply congrArg (fun z : Y ↦ A.cutoff y • z)
  apply Finset.sum_congr rfl
  intro j _
  change ((d:ℝ)/b)^A.grade j • A.term im j (((d:ℝ),p),y) =
    (d:ℝ)^A.grade j • GaussianPrimary.chirpedPiece im _ _ ((b:ℝ)⁻¹^A.grade j • _) ((b:ℝ)⁻¹^A.grade j • _) y
  simp only [chirpedPiece_common_scale,smul_smul,div_eq_mul_inv,mul_pow] <;> rfl

theorem sum_original_identity (d : ℝ) (p : P) (im : Bool) (y : X) :
    A.cutoff y • A.sum d d p im y =
      GaussianPrimary.finiteAmplitude A.cutoff A.grade (A.term im) ((d,p),y) := rfl

def sumPrice (N : ℕ) : ℝ≥0 := (Fintype.card J:ℝ≥0)*A.coefficientPrice N
def gaussianSumPrice (N : ℕ) : ℝ≥0 := (2:ℝ≥0)^N*A.gaussianPrice N*A.sumPrice N

theorem sum_jet (N : ℕ) {t : ℝ} (ht : |t| ≤ 1) (d : ℝ) (hd : d ∈ A.kernelWidth)
    (p : P) (hp : p ∈ A.parameters) (Z : Set X) (hZ : Z ⊆ tsupport A.cutoff) (im : Bool) :
    ForcingJet N oneWidth univ Z (A.sum t d p im) (A.sumPrice N) := by
  have read := A.purchased N d hd p hp Z hZ
  have pieces (j : J) : ForcingJet N oneWidth univ Z (fun y ↦ t^A.grade j • A.term im j ((d,p),y))
      (A.coefficientPrice N) := by
    apply (ForcingJet.scale isOpen_univ (subset_univ Z) (t^A.grade j) (read.2.2 im j)).increase
    rw [abs_pow]
    exact mul_le_of_le_one_left (A.coefficientPrice N).2 (pow_le_one₀ (abs_nonneg t) ht)
  have summed := ForcingJet.sum isOpen_univ (subset_univ Z) Finset.univ _ (fun _ : J ↦ (A.coefficientPrice N:ℝ))
    (fun j _ ↦ pieces j)
  simpa only [sum,sumPrice,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast] using! summed

theorem gaussian_sum_jet (N : ℕ) {t : ℝ} (ht : |t| ≤ 1) (d : ℝ) (hd : d ∈ A.kernelWidth)
    (p : P) (hp : p ∈ A.parameters) (Z : Set X) (hZ : Z ⊆ tsupport A.cutoff) (im : Bool) :
    ForcingJet N oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • A.sum t d p im y) (A.gaussianSumPrice N) := by
  have total := ForcingJet.product isOpen_univ (subset_univ Z) (A.purchased N d hd p hp Z hZ).1
    (A.sum_jet N ht d hd p hp Z hZ im)
  simpa [gaussianSumPrice] using total

section Placement
variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]

/-- Make the law-indexed Gaussian mark from that finite menu. This
installs the very two chirped sums whose derivatives are purchased. -/
def material
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s : «ι») (center : E n) (ξ : StrongDual ℝ (E n)) (d : {r : ℝ // 0 < r})
    (fits : primaryCutoffBody A.cutoff center d ⊆ (site.chart s).target)
    (inside : (site.chart s).symm '' primaryCutoffBody A.cutoff center d ⊆ site.window s)
    (p : P) (t : ℝ) : FixedGaussianMaterial site where
  source := s
  center := center
  width := d
  frequency := ξ
  cutoff := A.cutoff
  regular := A.smoothCutoff
  compact := A.compactCutoff
  cosine := A.sum t d p false
  sine := A.sum t d p true
  cosine_regular := A.sum_smooth t d p false
  sine_regular := A.sum_smooth t d p true
  target := fits
  window := inside

/-- The three primitive rows of the fixed moment velocity theorem are
all outputs of the menu. The normalized image of the native cutoff
body lies inside its original compact normalized support. -/
theorem material_profile
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s : «ι») (center : E n) (ξ : StrongDual ℝ (E n)) (d : {r : ℝ // 0 < r})
    (fits : primaryCutoffBody A.cutoff center d ⊆ (site.chart s).target)
    (inside : (site.chart s).symm '' primaryCutoffBody A.cutoff center d ⊆ site.window s)
    (N : ℕ) (p : P) (hp : p ∈ A.parameters) (hd : (d:ℝ) ∈ A.kernelWidth)
    (t : ℝ) (ht : |t| ≤ 1) :
    let B : FixedGaussianMaterial site := A.material site s center ξ d fits inside p t
    let Z := GaussianPrimary.offset B.center B.width '' B.body
    ForcingJet N oneWidth univ Z B.cutoff (A.cutoffPrice N) ∧
      ForcingJet N oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) (A.gaussianSumPrice N) ∧
      ForcingJet N oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) (A.gaussianSumPrice N) := by
  intro B Z
  have inZ : Z ⊆ tsupport A.cutoff := by
    rintro _ ⟨y,hy,rfl⟩
    exact (primaryCutoffBody_offset A.cutoff center d y).1 hy
  exact ⟨(A.purchased N d hd p hp Z inZ).2.1,A.gaussian_sum_jet N ht d hd p hp Z inZ false,
    A.gaussian_sum_jet N ht d hd p hp Z inZ true⟩

/-- Directly fill the original of_finite producer, including its two
position germs. This form uses C's unscaled terms. Its common price
is fixed by the menu before d and b are known. -/
def sampled_original_material
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s : «ι») (center : E n) (ξ : StrongDual ℝ (E n)) (d : {r : ℝ // 0 < r})
    (fits : primaryCutoffBody A.cutoff center d ⊆ (site.chart s).target)
    (inside : (site.chart s).symm '' primaryCutoffBody A.cutoff center d ⊆ site.window s)
    (N : ℕ) (p : P) (hp : p ∈ A.parameters) (hd : (d:ℝ) ∈ A.kernelWidth)
    (b : Pos) (band : (d:ℝ) ≤ b) (small : (b:ℝ) ≤ 1) :
    let B : FixedGaussianMaterial site := A.material site s center ξ d fits inside p (d:ℝ)
    SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal) (B.onManifold B.nativeImag)
      (B.extension.phase ∘ (B.chart.symm : X → M)) ((d:ℝ)^2) N := by
  intro B
  let Z := GaussianPrimary.offset center d '' B.body
  have inZ : Z ⊆ tsupport A.cutoff := by
    rintro _ ⟨y,hy,rfl⟩
    exact (primaryCutoffBody_offset A.cutoff center d y).1 hy
  have bought := A.purchased (N+1) d hd p hp Z inZ
  exact SampledGaussianMaterial.of_finite B.chart B.body _ _ _ N d b band center ξ A.cutoff A.grade p
    (A.term false) (A.term true) B.extension.buffer univ B.extension.openBuffer isOpen_univ B.extension.bodyIn
    B.extension.domainIn (fun _ _ ↦ mem_univ _) B.extension.agrees (A.gaussianPrice (N+1)) (A.cutoffPrice (N+1))
    (fun _ ↦ A.coefficientPrice (N+1))
    (fun x hx ↦ (B.real_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds)
    (fun x hx ↦ (B.imag_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds)
    bought.1 bought.2.1 (fun j ↦ ⟨primary_unscaled_term_buffer (bought.2.2 false j) b small (A.grade j),
      primary_unscaled_term_buffer (bought.2.2 true j) b small (A.grade j)⟩)

/-- The analogous direct consumer for explicitly buffer-scaled original
coefficients. The defining formula d/b is protected by the original
band d≤b. No bound on an arbitrary family depending singularly on b
is inferred from smoothness at each positive b. -/
def sampled_buffer_material
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (s : «ι») (center : E n) (ξ : StrongDual ℝ (E n)) (d : {r : ℝ // 0 < r})
    (fits : primaryCutoffBody A.cutoff center d ⊆ (site.chart s).target)
    (inside : (site.chart s).symm '' primaryCutoffBody A.cutoff center d ⊆ site.window s)
    (N : ℕ) (p : P) (hp : p ∈ A.parameters) (hd : (d:ℝ) ∈ A.kernelWidth)
    (b : Pos) (band : (d:ℝ) ≤ b) :
    let B : FixedGaussianMaterial site := A.material site s center ξ d fits inside p ((d:ℝ)/b)
    SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal) (B.onManifold B.nativeImag)
      (B.extension.phase ∘ (B.chart.symm : X → M)) ((d:ℝ)^2) N := by
  intro B
  let Z := GaussianPrimary.offset center d '' B.body
  have inZ : Z ⊆ tsupport A.cutoff := by
    rintro _ ⟨y,hy,rfl⟩
    exact (primaryCutoffBody_offset A.cutoff center d y).1 hy
  have bought := A.purchased (N+1) d hd p hp Z inZ
  let terms := fun im j ↦ primaryBufferTerm A.grade b (A.term im) j
  have shape (im : Bool) :
      (fun y ↦ A.cutoff y • A.sum ((d:ℝ)/b) d p im y) =
        fun y ↦ GaussianPrimary.finiteAmplitude A.cutoff A.grade (terms im) (((d:ℝ),p),y) := by
    funext y
    apply congrArg (fun v : Y ↦ A.cutoff y • v)
    apply Finset.sum_congr rfl
    intro j _
    simp only [terms,primaryBufferTerm,smul_smul,div_eq_mul_inv,mul_pow]
  have realShape : B.realShape = fun y ↦ GaussianPrimary.finiteAmplitude A.cutoff A.grade (terms false) (((d:ℝ),p),y) :=
    shape false
  have imagShape : B.imagShape = fun y ↦ GaussianPrimary.finiteAmplitude A.cutoff A.grade (terms true) (((d:ℝ),p),y) :=
    shape true
  apply SampledGaussianMaterial.of_finite B.chart B.body _ _ _ N d b band center ξ A.cutoff A.grade p
    (terms false) (terms true) B.extension.buffer univ B.extension.openBuffer isOpen_univ B.extension.bodyIn
    B.extension.domainIn (fun _ _ ↦ mem_univ _) B.extension.agrees (A.gaussianPrice (N+1)) (A.cutoffPrice (N+1))
    (fun _ ↦ A.coefficientPrice (N+1))
  · intro x hx
    have re := (B.real_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds
    change B.onManifold B.nativeReal (B.chart.symm x) = GaussianPrimary.realPosition ξ B.realShape B.imagShape center d x at re
    simpa only [Function.comp_apply,realShape,imagShape] using! re
  · intro x hx
    have im := (B.imag_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds
    change B.onManifold B.nativeImag (B.chart.symm x) = GaussianPrimary.imagPosition ξ B.realShape B.imagShape center d x at im
    simpa only [Function.comp_apply,realShape,imagShape] using! im
  · exact bought.1
  · exact bought.2.1
  · intro j
    exact ⟨primaryBufferTerm_paid A.grade b (A.term false) j d p Z (N+1) _ (bought.2.2 false j),
      primaryBufferTerm_paid A.grade b (A.term true) j d p Z (N+1) _ (bought.2.2 true j)⟩

end Placement
section FixedRule
private local instance menuFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])
open MeasureTheory
variable {M «ι» Θ V : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [Fintype «ι»] [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {μ : Measure Θ} {moment : Θ → V} {labels : ℕ}
variable (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (source : Θ → «ι») (center : Θ → E n) (ξ : Θ → StrongDual ℝ (E n)) (spatial : Θ → {r : ℝ // 0 < r})
    (target : ∀ θ, primaryCutoffBody A.cutoff (center θ) (spatial θ) ⊆ (site.chart (source θ)).target)
    (window : ∀ θ, (site.chart (source θ)).symm '' primaryCutoffBody A.cutoff (center θ) (spatial θ)
      ⊆ site.window (source θ))
variable (parameter : Θ → P) (t : Θ → ℝ) (R : PositiveMomentRule μ moment labels)
local notation "Dₚ" => (fun θ ↦ A.material site (source θ) (center θ) (ξ θ) (spatial θ)
  (target θ) (window θ) (parameter θ) (t θ))
variable (other : (ℕ ⊕ ℕ) → M → ℝ) (wOther : (ℕ ⊕ ℕ) → ℝ)
local notation "waveₚ" => (fun i : Fin labels ↦ ((spatial (R.node i)):ℝ)^2)
local notation "Φₚ" => fixedGaussianMaterial_phases site Dₚ R other
local notation "λₚ" => fixedGaussianMaterial_waves site Dₚ R wOther
local notation "Lₚ" => site.withMaterialPhases Φₚ λₚ
local notation "cellsₚ" => fixedLabelCells labels
local notation "Gₚ" => ((FixedGaussianMaterial.family Dₚ).select R.node)
variable {m depth : ℕ} {K fee : ℝ}

/-- The fixed-rule stage window from the joint coefficient menu.
The only bounds read at a selected node concern its original
coordinates, its spatial band, and its affine frequency. Neither
normalized profile jets nor completed velocity prices are supplied. -/
theorem fixedMomentWindow
    (cost : SampledPrimaryCosts cellsₚ R.indexMass id Gₚ waveₚ Lₚ m depth K fee)
    (order k : ℕ) (grade : k ≤ order)
    (a β η : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (x : Fin labels → ℝ) (radii : ∀ i, ((spatial (R.node i)):ℝ) = Real.sqrt (site.amplitude^(x i)))
    (kinds : ∀ i, x i = a ∨ x i = a+2*β) (y : ℝ) (kind : y = a ∨ y = a+2*β)
    (membership : ∀ i, parameter (R.node i) ∈ A.parameters) (sizes : ∀ i, ((spatial (R.node i)):ℝ) ∈ A.kernelWidth)
    (factors : ∀ i, |t (R.node i)| ≤ 1) (frequency chart : ℝ≥0) (freq : ∀ i, ‖ξ (R.node i)‖ ≤ frequency)
    (charts : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    let cover := fixedGaussianMaterial_primaryCover site Dₚ R other wOther cost
    let U := (cost.components cellsₚ R.indexMass id Gₚ waveₚ).selected
    let ell : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let C := (2:ℝ≥0)^(order+1)*A.cutoffPrice (order+1)*A.gaussianSumPrice (order+1)
    let price := sampledPrimarySeedRate (ForcingSeedRate.fixed labels) 1 C frequency chart order
    cover.countRate = labels ∧ cover.loss = 0 ∧ (Lₚ).observedVelocityWindow U b k ell price (β+η) 0 z :=
  fixedGaussianMaterial_primary_window site Dₚ R other wOther cost order k grade a β η ha hβ hη x radii kinds
    y kind (A.cutoffPrice (order+1)) (A.gaussianSumPrice (order+1)) frequency chart
    (fun i ↦ A.material_profile site (source (R.node i)) (center (R.node i)) (ξ (R.node i)) (spatial (R.node i))
      (target (R.node i)) (window (R.node i)) (order+1) (parameter (R.node i)) (membership i)
      (sizes i) (t (R.node i)) (factors i)) freq charts b z hz

/-- For an actual homogeneous buffer coefficient the scalar band
condition required by fixedMomentWindow follows before choosing any
of its operator prices. -/
theorem buffer_ratio_admitted {d b : Pos} (inside : (d:ℝ) ≤ b) : |(d:ℝ)/b| ≤ 1 := by
  rw [abs_of_nonneg (div_nonneg d.property.le b.property.le)]
  exact (div_le_one b.property).2 inside

end FixedRule
end PrimaryChirpedMenu


/-- Differentiating a mask costs one inverse power of its own width,
even when observations take place at a much finer scale. -/
theorem primary_mask_direction_jet {m : ℕ} {w δ : Pos} {O Z : Set X} {θ : X → ℝ}
    {A : ℝ} (op : IsOpen O) (seen : Z ⊆ O) (within : (δ:ℝ) ≤ w)
    (mask : ForcingJet (m+1) w O Z θ A) (v : X) :
    ForcingJet m δ O Z (fun x ↦ fderiv ℝ θ x v) (A/(w:ℝ)*‖v‖) := by
  have dw : ForcingJet m w O Z (fderiv ℝ θ) (A/(w:ℝ)) := by
    apply ForcingJet.derivative op mask.smooth (div_nonneg mask.budget.2.1 w.property.le)
    intro k hk x hx
    apply (le_div_iff₀ w.property).mpr
    calc
      _ = (w:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) θ x‖ := by rw [pow_succ]; ring
      _ ≤ A := mask.budget.2.2 (k+1) (Nat.succ_le_succ hk) x hx
  have dδ : ForcingJet m δ O Z (fderiv ℝ θ) (A/(w:ℝ)) := by
    simpa only [max_eq_left ((div_le_one w.property).2 within),one_pow,one_mul] using
      dw.change_width (v := δ) (U' := O) (Z' := Z) (le_refl m) Subset.rfl Subset.rfl
  let ev : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have price : ‖ev‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun L ↦ (L.le_opNorm v).trans_eq (mul_comm _ _))
  exact (ForcingJet.linear op seen ev dδ).increase
    ((mul_le_mul_of_nonneg_right price dδ.budget.2.1).trans_eq (mul_comm _ _))

/-- Price the actual two cross terms of a masked displacement. The
factor of w must be purchased in the tangential pairings, independently
of the estimate for the unmasked metric variation. No localization of
the derivative of the mask to a Gaussian tail is used. -/
theorem primary_masked_variation_jet {m : ℕ} {w δ : Pos} {O Z : Set X} {θ : X → ℝ}
    {A g R T : ℝ} (op : IsOpen O) (seen : Z ⊆ O) (within : (δ:ℝ) ≤ w)
    (mask : ForcingJet (m+1) w O Z θ A)
    (base field : X → Y) (strain : X → ℝ) (u v : X)
    (uncut : ForcingJet m δ O Z strain (g*R*‖u‖*‖v‖))
    (tangent : ∀ a : X, ForcingJet m δ O Z
      (fun x ↦ inner ℝ (fderiv ℝ base x a) (field x)) (g*(w:ℝ)*T*‖a‖)) :
    ForcingJet m δ O Z (fun x ↦ θ x * strain x +
      (fderiv ℝ θ x v * inner ℝ (fderiv ℝ base x u) (field x) +
       fderiv ℝ θ x u * inner ℝ (field x) (fderiv ℝ base x v)))
      (g*((2:ℝ)^m*A*(R+2*T))*‖u‖*‖v‖) := by
  have low : ForcingJet m δ O Z θ A := by
    simpa only [max_eq_left ((div_le_one w.property).2 within),one_pow,one_mul] using
      mask.change_width (v := δ) (U' := O) (Z' := Z) (Nat.le_succ m) Subset.rfl Subset.rfl
  have left := ForcingJet.product op seen (primary_mask_direction_jet op seen within mask v) (tangent u)
  have right := ForcingJet.product op seen (primary_mask_direction_jet op seen within mask u) (tangent v)
  have joined := ForcingJet.add op seen (ForcingJet.product op seen low uncut)
    (ForcingJet.add op seen left right)
  apply ForcingJet.congr op seen (joined.increase (le_of_eq (show _ =
    g*((2:ℝ)^m*A*(R+2*T))*‖u‖*‖v‖ by
      have nz : (w:ℝ) ≠ 0 := w.property.ne'
      field_simp [nz] <;> ring)))
  intro x _
  simp only [Pi.add_apply,smul_eq_mul]
  rw [real_inner_comm (field x) (fderiv ℝ base x v)]

#print axioms primary_mask_direction_jet
#print axioms primary_masked_variation_jet
#print axioms primary_spatialJet_joint
#print axioms exists_primary_chirped_menu_prices
#print axioms PrimaryChirpedMenu.sum_buffer_identity
#print axioms PrimaryChirpedMenu.material_profile
#print axioms PrimaryChirpedMenu.sampled_original_material
#print axioms PrimaryChirpedMenu.sampled_buffer_material
#print axioms PrimaryChirpedMenu.fixedMomentWindow

end CriticalEmbedding.Convergence
end
