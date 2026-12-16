import CriticalEmbedding.Endpoint.PrimaryFeedbackAssembly
import CriticalEmbedding.Endpoint.GaussianPrimaryKernel
import CriticalEmbedding.Correction.Phase1.AffineMaterialJets
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows
import CriticalEmbedding.NewBatch08.SampledPacketPrices

/-! The primary fields in the finite quadrature retain their original
Gaussian envelope, eigenvalue and cell mass. Differentiating their
carrier-stripped velocities occurs at the spatial radius d. Their
wavelength is d². -/

noncomputable section
open Set Filter Function Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
variable {n : ℕ} {M «ι» Θ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M]
set_option quotPrecheck false
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {d : ℝ // 0 < d}
local notation "oneWidth" => (⟨1,one_pos⟩ : Pos)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key «ι» n M
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- Purchase one normalized, finitely graded primary profile. The powers
of the spatial radius pay for the coefficient losses at the installation
buffer b. The cutoff and Gaussian are differentiated in the Y variable. -/
theorem primary_finite_profile_jet {J P : Type*} [Fintype J] (N : ℕ)
    (d b : Pos) (band : (d:ℝ) ≤ b) (p : P) (χ : X → ℝ) (grade : J → ℕ)
    (piece : J → (ℝ × P) × X → Y) (U Z : Set X) (openU : IsOpen U) (inside : Z ⊆ U)
    (g c : ℝ) (K : J → ℝ)
    (gaussian : ForcingJet N oneWidth U Z GaussianPrimary.envelope g)
    (cut : ForcingJet N oneWidth U Z χ c)
    (terms : ∀ i, ForcingJet N oneWidth U Z (fun y ↦ piece i (((d:ℝ),p),y))
      ((b:ℝ)⁻¹^(grade i)*K i)) (positive : ∀ i, 0 ≤ K i) :
    ForcingJet N oneWidth U Z
      (fun y ↦ GaussianPrimary.envelope y • GaussianPrimary.finiteAmplitude χ grade piece (((d:ℝ),p),y))
      ((2:ℝ)^N*g*((2:ℝ)^N*c*(∑ i,K i))) := by
  classical
  have each (i : J) : ForcingJet N oneWidth U Z
      (fun y ↦ (d:ℝ)^(grade i) • piece i (((d:ℝ),p),y)) (K i) := by
    apply (ForcingJet.scale openU inside ((d:ℝ)^(grade i)) (terms i)).increase
    rw [abs_of_nonneg (pow_nonneg d.property.le _),← mul_assoc,← mul_pow]
    have ratio : (d:ℝ)*(b:ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]; exact (div_le_one b.property).2 band
    exact mul_le_of_le_one_left (positive i) (pow_le_one₀ (mul_nonneg d.property.le (inv_nonneg.mpr b.property.le)) ratio)
  have finite := ForcingJet.sum openU inside Finset.univ _ K (fun i _ ↦ each i)
  exact ForcingJet.product openU inside gaussian (ForcingJet.product openU inside cut finite)

/-- The factor d² in the actual reconstructed position cancels exactly
against the wavelength. Pullback of its normalized profile has no loss
in d when derivatives are read at radius d. -/
theorem gaussianPrimary_positionAmplitude_slow (N : ℕ) (d : Pos) (center : X) (a : X → Y)
    (U Q Z : Set X) (openQ : IsOpen Q) (maps : MapsTo (GaussianPrimary.offset center d) U Q)
    (inside : Z ⊆ U) (C : ℝ)
    (profile : ForcingJet N oneWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • a y) C) :
    ForcingJet N d U Z (GaussianPrimary.positionAmplitude a center d) ((d:ℝ)^2*C) := by
  let f := fun y ↦ GaussianPrimary.envelope y • a y
  have reg : ContDiff ℝ ∞ (GaussianPrimary.offset center (d:ℝ)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have smooth : ContDiffOn ℝ ∞ (GaussianPrimary.positionAmplitude a center d) U :=
    (profile.smooth.comp reg.contDiffOn maps).const_smul _
  refine ⟨smooth,smooth.of_le (by simp),mul_nonneg (sq_nonneg _) profile.budget.2.1,?_⟩
  intro k hk x hx
  have affine := physical_increment_jet_factors openQ (V := f) k (profile.smooth.of_le (by simp))
    center (d:ℝ) d x (maps (inside hx))
  have equal : GaussianPrimary.positionAmplitude a center d =
      fun y ↦ ((d:ℝ)*d) • f ((d:ℝ)⁻¹ • (y-center)) := by
    funext y; simp only [GaussianPrimary.positionAmplitude,GaussianPrimary.offset,f,pow_two]
  have sample := profile.budget.2.2 k hk _ (Set.mem_image_of_mem (GaussianPrimary.offset center d) hx)
  change (1:ℝ)^k*‖iteratedFDeriv ℝ k f (GaussianPrimary.offset center d x)‖ ≤ C at sample
  rw [one_pow,one_mul] at sample
  rw [equal,affine,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg d.property.le d.property.le) (pow_nonneg (inv_nonneg.mpr d.property.le) k))]
  have cancel : (d:ℝ)^k*(((d:ℝ)*d)*(d:ℝ)⁻¹^k) = (d:ℝ)^2 := by
    calc
      _ = ((d:ℝ)*(d:ℝ)⁻¹)^k*(d:ℝ)^2 := by rw [mul_pow]; ring
      _ = _ := by simp [d.property.ne']
  rw [← mul_assoc,cancel]
  exact mul_le_mul_of_nonneg_left sample (sq_nonneg _)

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of a single registered affine letter is the same
constant covector throughout its native placement neighborhood. -/
theorem primary_affine_phase_jet (N : ℕ) (d : Pos) (U Z : Set X) (openU : IsOpen U)
    (inside : Z ⊆ U) (φ : X → ℝ) (ξ : StrongDual ℝ X) (center : X)
    (same : EqOn φ (GaussianPrimary.phase ξ center) U) :
    ContDiffOn ℝ ∞ φ U ∧ ForcingJet N d U Z (fderiv ℝ φ) ‖ξ‖ := by
  have smooth : ContDiff ℝ ∞ (GaussianPrimary.phase ξ center) := ξ.contDiff.comp (contDiff_id.sub contDiff_const)
  have deriv (x : X) : HasFDerivAt (GaussianPrimary.phase ξ center) ξ x := by
    have h : HasFDerivAt (GaussianPrimary.phase ξ center) (ξ.comp (ContinuousLinearMap.id ℝ X)) x :=
      ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const center)
    simpa only [ContinuousLinearMap.comp_id] using h
  have c : ForcingJet N d U Z (fun _ : X ↦ ξ) ‖ξ‖ := by
    refine ⟨contDiffOn_const,contDiffOn_const,norm_nonneg _,?_⟩
    intro k _ z _
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) ξ,Pi.zero_apply,norm_zero,mul_zero]
      exact norm_nonneg _
  exact ⟨smooth.contDiffOn.congr same,c.congr openU inside (fun y hy ↦
    ((same.eventuallyEq_of_mem (openU.mem_nhds hy)).fderiv_eq).trans (deriv y).fderiv)⟩

/-- Demodulate one actual sampled pair. Its placement is on the
original open solving patch. The material phase only needs to agree
with the affine letter there. -/
theorem sampled_gaussian_native_velocity {W : QuarticWeight n M} (i : Fin W.count)
    (key : Key) (tab : WeightCarrierTable W) (φ : Key → X → ℝ) («λ₀» : Key → ℝ)
    (sameKey : tab.phase i = materialIntegerPhase (Finsupp.single key 1) φ «λ₀»)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (hI : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField i))
    (N : ℕ) (d : Pos) (small : (d:ℝ) ≤ 1) (wave : «λ₀» key = (d:ℝ)^2)
    (U Q Z : Set X) (openU : IsOpen U) (openQ : IsOpen Q) (inside : Z ⊆ U) (target : U ⊆ e.target)
    (center : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ C : ℝ)
    (maps : MapsTo (GaussianPrimary.offset center d) U Q) (letter : EqOn (φ key) (GaussianPrimary.phase ξ center) U)
    (realPos : EqOn (W.realField i ∘ (e.symm : X → M)) (ρ • GaussianPrimary.realPosition ξ a b center d) U)
    (imagPos : EqOn (W.imagField i ∘ (e.symm : X → M)) (ρ • GaussianPrimary.imagPosition ξ a b center d) U)
    (realProfile : ForcingJet (N+1) oneWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • a y) C)
    (imagProfile : ForcingJet (N+1) oneWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • b y) C) :
    let fee := |ρ| * C*(1+(2:ℝ)^N*‖ξ‖)
    ForcingJet N d U Z (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).1) fee ∧
    ForcingJet N d U Z (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).2) fee := by
  classical
  intro fee
  let m : Key →₀ ℤ := Finsupp.single key 1
  let P := GaussianPrimary.positionAmplitude a center d
  let S := GaussianPrimary.positionAmplitude b center d
  let w := (d:ℝ)^2
  have hw : 0 < w := sq_pos_of_pos d.property
  have support : m.support = {key} := by simp [m]
  have mem (l : Key) (hl : l ∈ m.support) : l = key := by simpa only [support,Finset.mem_singleton] using hl
  have phaseJet : ContDiffOn ℝ ∞ (φ key) U ∧ ForcingJet N d U Z (fderiv ℝ (φ key)) ‖ξ‖ := primary_affine_phase_jet N d U Z openU inside (φ key) ξ center letter
  have rp := ForcingJet.scale openU inside ρ (gaussianPrimary_positionAmplitude_slow (N+1) d center a U Q Z openQ maps inside C realProfile)
  have ip := ForcingJet.scale openU inside ρ (gaussianPrimary_positionAmplitude_slow (N+1) d center b U Q Z openQ maps inside C imagProfile)
  have env := ForcingEnvelopePrices.of_slow_jets openU inside hw rp ip
  have carrier (y : X) (hy : y ∈ U) :
      tab.phase i y = Complex.exp (((GaussianPrimary.phase ξ center y / (d:ℝ)^2 : ℝ) : ℂ)*Complex.I) := by
    rw [sameKey]
    change (∏ l ∈ m.support, Complex.exp (Complex.I*((φ l y/«λ₀» l:ℝ):ℂ))^(m l)) = _
    simp only [support,Finset.prod_singleton,m,Finsupp.single_eq_same,zpow_one,wave,letter hy,mul_comm Complex.I]
  have both := fullIntegerVelocityOperators_of_envelope tab e he i hI m φ «λ₀» w hw sameKey
    (fun l hl ↦ by rw [mem l hl,wave])
    N d U Z openU inside target (ρ • P) (ρ • S) (fun _ ↦ ‖ξ‖) _ _ env
    (fun l hl ↦ by rw [mem l hl]; exact phaseJet.1)
    (fun l hl ↦ by rw [mem l hl]; exact phaseJet.2) (by
      intro y hy c
      filter_upwards [openU.mem_nhds hy] with x hx
      have re := realPos hx
      have im := imagPos hx
      change W.realField i (e.symm x) = ρ • GaussianPrimary.realPosition ξ a b center d x at re
      change W.imagField i (e.symm x) = ρ • GaussianPrimary.imagPosition ξ a b center d x at im
      rw [re,im,carrier x hx]
      let t := Complex.exp (((GaussianPrimary.phase ξ center x/(d:ℝ)^2:ℝ):ℂ)*Complex.I)
      let B := t*integerComplexEnvelope P S c x
      change ((ρ*B.re : ℝ):ℂ)+Complex.I*((ρ*B.im : ℝ):ℂ) =
        t*(((ρ*P x c:ℝ):ℂ)+Complex.I*((ρ*S x c:ℝ):ℂ))
      have eq : (B.re:ℂ)+Complex.I*(B.im:ℂ) = B := by simpa only [mul_comm Complex.I] using Complex.re_add_im B
      push_cast
      calc
        _ = (ρ:ℂ)*((B.re:ℂ)+Complex.I*(B.im:ℂ)) := by ring
        _ = _ := by rw [eq]; dsimp only [B,integerComplexEnvelope]; ring)
  have freq : (∑ l ∈ m.support, |(m l:ℝ)*(w/«λ₀» l)| * ‖ξ‖) = ‖ξ‖ := by
    simp [support,m,wave,w,d.property.ne']
  have bound : (d:ℝ)⁻¹*(|ρ| * ((d:ℝ)^2*C)) +
      (2:ℝ)^N*(∑ l ∈ m.support, |(m l:ℝ)*(w/«λ₀» l)| * ‖ξ‖)*(w⁻¹*(|ρ| * ((d:ℝ)^2*C))) ≤ fee := by
    rw [freq]
    have ec : w⁻¹*(|ρ| * ((d:ℝ)^2*C)) = |ρ| * C := by dsimp [w]; field_simp [d.property.ne'] <;> ring
    have dc : (d:ℝ)⁻¹*(|ρ| * ((d:ℝ)^2*C)) = (d:ℝ)*(|ρ| * C) := by field_simp [d.property.ne'] <;> ring
    rw [dc,ec]
    have lo := mul_le_of_le_one_left (mul_nonneg (abs_nonneg ρ) realProfile.budget.2.1) small
    dsimp only [fee]
    linarith
  exact ⟨both.1.increase bound,both.2.increase bound⟩

/-- Read the normalized shapes from the early Schwartz seminorms on
the whole parameter space. No extremum over subsequently chosen sites
or supports occurs in this estimate. -/
theorem primary_normalized_schwartz_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (f : SchwartzMap X V) (U Z : Set X) :
    ForcingJet N oneWidth U Z (f : X → V) (NewBatch08.schwartzPacketPrice 0 N f) := by
  have raw (k : ℕ) (hk : k ≤ N) (y : X) :
      ‖iteratedFDeriv ℝ k (f : X → V) y‖ ≤ NewBatch08.schwartzPacketPrice 0 N f := by
    have b := NewBatch08.centeredProfile_jet_le (d := 1) one_pos (0:X) y f 0 N k hk
    rw [NewBatch08.centeredProfile_weighted_jet_eq one_pos (0:X) y f k] at b
    simpa only [pow_zero,one_mul,inv_one,sub_zero,one_smul] using b
  have smooth : ContDiffOn ℝ ∞ (f : X → V) U := (f.smooth ⊤).contDiffOn
  refine ⟨smooth,smooth.of_le (by simp),(norm_nonneg _).trans (raw 0 (Nat.zero_le _) 0),?_⟩
  intro k hk x _
  simpa only [one_pow,one_mul] using raw k hk x

/-- The physically rescaled support of a normalized cutoff. The
Gaussian itself is everywhere positive. -/
def primaryCutoffBody (χ : X → ℝ) (center : X) (d : Pos) : Set X :=
  (fun y : X ↦ center+(d:ℝ) • y) '' tsupport χ

theorem primaryCutoffBody_compact (χ : X → ℝ) (support : HasCompactSupport χ) (center : X) (d : Pos) :
    IsCompact (primaryCutoffBody χ center d) :=
  support.image (continuous_const.add (continuous_id.const_smul (d : ℝ)))

theorem primaryCutoffBody_offset (χ : X → ℝ) (center : X) (d : Pos) (x : X) :
    x ∈ primaryCutoffBody χ center d ↔ GaussianPrimary.offset center d x ∈ tsupport χ := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [GaussianPrimary.offset_centered d.property.ne']
  · intro hx
    refine ⟨GaussianPrimary.offset center d x,hx,?_⟩
    simp only [GaussianPrimary.offset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
    abel

/-- The two carrier positions vanish off the rescaled *actual cutoff*.
The same cutoff multiplies every graded term in each quadrature. -/
theorem primary_gaussian_cutoff_exterior {J P : Type*} [Fintype J] (χ : X → ℝ)
    (center : X) (d : Pos) (ξ : StrongDual ℝ X) (g : J → ℕ) (p : P)
    (r t : J → (ℝ × P) × X → Y) (x : X) (outside : x ∉ primaryCutoffBody χ center d) :
    let a := fun y ↦ GaussianPrimary.finiteAmplitude χ g r (((d:ℝ),p),y)
    let b := fun y ↦ GaussianPrimary.finiteAmplitude χ g t (((d:ℝ),p),y)
    GaussianPrimary.realPosition ξ a b center d x = 0 ∧ GaussianPrimary.imagPosition ξ a b center d x = 0 := by
  intro a b
  have z := image_eq_zero_of_notMem_tsupport (fun inside ↦ outside ((primaryCutoffBody_offset χ center d x).2 inside))
  have ra : GaussianPrimary.positionAmplitude a center d x = 0 := by
    simp [GaussianPrimary.positionAmplitude,a,GaussianPrimary.finiteAmplitude,z]
  have rb : GaussianPrimary.positionAmplitude b center d x = 0 := by
    simp [GaussianPrimary.positionAmplitude,b,GaussianPrimary.finiteAmplitude,z]
  constructor <;> ext i <;> simp [GaussianPrimary.realPosition,GaussianPrimary.imagPosition,ra,rb]

/-- A true native zero extension on the chart, with its constant
sample coefficient. This supplies either support field of the existing
sampled-primary cover. -/
theorem primary_sampled_placement_support [T2Space M] (e : OpenPartialHomeomorph M X)
    (Ω K : Set X) (compact : IsCompact K) (target : K ⊆ e.target) (f : X → Y) (ρ : ℝ)
    (off : ∀ y ∈ Ω, y ∉ K → f y = 0) :
    tsupport (ρ • integerReturnPlace e Ω f) ⊆ e.symm '' K := by
  classical
  apply closure_minimal _ (compact.image_of_continuousOn (e.symm.continuousOn.mono target)).isClosed
  intro x hx
  by_contra absent
  apply hx
  rw [Pi.smul_apply,integerReturnPlace_apply]
  split_ifs with h
  · have out : e x ∉ K := fun inK ↦ absent ⟨e x,inK,e.left_inv h.1⟩
    rw [off _ h.2 out,smul_zero]
  · exact smul_zero _

/-- Source-side data for the chosen quadrature mark. The profile
bounds use normalized Gaussian coordinates. The positions are the
original *unweighted* global fields at that same mark. -/
structure SampledGaussianMaterial (e : OpenPartialHomeomorph M X) (K : Set X)
    (G₁ G₂ : M → Y) (φ : X → ℝ) (w : ℝ) (N : ℕ) where
  center : X
  frequency : StrongDual ℝ X
  spatial : Pos
  width : w = (spatial:ℝ)^2
  realShape : X → Y
  imagShape : X → Y
  native : Set X
  normalized : Set X
  openNative : IsOpen native
  openNormalized : IsOpen normalized
  marked : K ⊆ native
  target : native ⊆ e.target
  maps : MapsTo (GaussianPrimary.offset center spatial) native normalized
  phase : EqOn φ (GaussianPrimary.phase frequency center) native
  realPosition : EqOn (G₁ ∘ (e.symm : X → M)) (GaussianPrimary.realPosition frequency realShape imagShape center spatial) native
  imagPosition : EqOn (G₂ ∘ (e.symm : X → M)) (GaussianPrimary.imagPosition frequency realShape imagShape center spatial) native
  profile : ℝ≥0
  realJets : ForcingJet (N+1) oneWidth normalized (GaussianPrimary.offset center spatial '' K)
    (fun y ↦ GaussianPrimary.envelope y • realShape y) profile
  imagJets : ForcingJet (N+1) oneWidth normalized (GaussianPrimary.offset center spatial '' K)
    (fun y ↦ GaussianPrimary.envelope y • imagShape y) profile

/-- Construct the marked primary data using the original finite
transport coefficients, the native cutoff and the chart placement.
Only the individual normalized coefficients carry the buffer losses.
The two Gaussian position profiles are formed here. -/
def SampledGaussianMaterial.of_finite {J P : Type*} [Fintype J]
    (e : OpenPartialHomeomorph M X) (K : Set X) (G₁ G₂ : M → Y) (φ : X → ℝ) (N : ℕ)
    (d buffer : Pos) (band : (d:ℝ) ≤ buffer) (center : X) (ξ : StrongDual ℝ X)
    (χ : X → ℝ) (grade : J → ℕ) (p : P) (rr ii : J → (ℝ × P) × X → Y)
    (U Q : Set X) (openU : IsOpen U) (openQ : IsOpen Q) (body : K ⊆ U) (target : U ⊆ e.target)
    (maps : MapsTo (GaussianPrimary.offset center d) U Q) (phase : EqOn φ (GaussianPrimary.phase ξ center) U)
    (gauss cut : ℝ≥0) (price : J → ℝ≥0) :
    let a := fun y ↦ GaussianPrimary.finiteAmplitude χ grade rr (((d:ℝ),p),y)
    let b := fun y ↦ GaussianPrimary.finiteAmplitude χ grade ii (((d:ℝ),p),y)
    let Z := GaussianPrimary.offset center d '' K
    EqOn (G₁ ∘ (e.symm : X → M)) (GaussianPrimary.realPosition ξ a b center d) U →
    EqOn (G₂ ∘ (e.symm : X → M)) (GaussianPrimary.imagPosition ξ a b center d) U →
    ForcingJet (N+1) oneWidth Q Z GaussianPrimary.envelope gauss →
    ForcingJet (N+1) oneWidth Q Z χ cut →
    (∀ j, ForcingJet (N+1) oneWidth Q Z (fun y ↦ rr j (((d:ℝ),p),y))
        ((buffer:ℝ)⁻¹^(grade j)*(price j:ℝ)) ∧
      ForcingJet (N+1) oneWidth Q Z (fun y ↦ ii j (((d:ℝ),p),y)) ((buffer:ℝ)⁻¹^(grade j)*(price j:ℝ))) →
    SampledGaussianMaterial e K G₁ G₂ φ ((d:ℝ)^2) N := by
  intro a b Z placedRe placedIm G cutJet coeff
  have hZ : Z ⊆ Q := by rintro _ ⟨y,hy,rfl⟩; exact maps (body hy)
  let profile := (2:ℝ≥0)^(N+1)*gauss*((2:ℝ≥0)^(N+1)*cut*(∑ j,price j))
  refine ⟨center,ξ,d,rfl,a,b,U,Q,openU,openQ,body,target,maps,phase,placedRe,placedIm,profile,?_,?_⟩
  · simpa [profile] using primary_finite_profile_jet (N+1) d buffer band p χ grade rr Q Z openQ hZ
      (gauss:ℝ) (cut:ℝ) (fun j ↦ (price j:ℝ)) G cutJet (fun j ↦ (coeff j).1) (fun j ↦ (price j).2)
  · simpa [profile] using primary_finite_profile_jet (N+1) d buffer band p χ grade ii Q Z openQ hZ
      (gauss:ℝ) (cut:ℝ) (fun j ↦ (price j:ℝ)) G cutJet (fun j ↦ (coeff j).2) (fun j ↦ (price j).2)

section Chosen
variable [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] {rad : ℝ}
variable (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (intensity : Θ → ℝ)
    (wave : Fin cells.count → ℝ)
local notation "G₀" => G.reweight intensity
local notation "W₀" => cells.weightField law pick G₀ wave

/-- The cell and the material mark contribute two independent square
roots. They are scalar coefficients at the selected site and are
constant when the native observation variable is differentiated. -/
theorem sampledPrimary_positions_on_material (i : Fin cells.count) (e : OpenPartialHomeomorph M X)
    (U : Set X) (r t : X → Y)
    (realGerm : EqOn (G.realPosition (pick i) ∘ (e.symm : X → M)) r U)
    (imagGerm : EqOn (G.imagPosition (pick i) ∘ (e.symm : X → M)) t U) :
    let mass := Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i))
    EqOn ((W₀).realField i ∘ (e.symm : X → M)) (mass • r) U ∧
      EqOn ((W₀).imagField i ∘ (e.symm : X → M)) (mass • t) U := by
  intro mass
  constructor
  · intro y hy
    change Real.sqrt (cells.weight law i) • (Real.sqrt (intensity (pick i)) • G.realPosition (pick i) (e.symm y)) = mass • r y
    rw [show G.realPosition (pick i) (e.symm y) = r y from realGerm hy,smul_smul]
  · intro y hy
    change Real.sqrt (cells.weight law i) • (Real.sqrt (intensity (pick i)) • G.imagPosition (pick i) (e.symm y)) = mass • t y
    rw [show G.imagPosition (pick i) (e.symm y) = t y from imagGerm hy,smul_smul]

/-- A law-mass and intensity cap suffices to buy all sampled scalars,
including marks of zero mass. The law can also be a finite
unnormalized measure. -/
theorem sampledPrimary_mass_bound (i : Fin cells.count) (mass material : ℝ≥0)
    (lawBound : law.real univ ≤ (mass:ℝ)^2) (value : intensity (pick i) ≤ (material:ℝ)^2) :
    Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i)) ≤ (mass:ℝ)*material := by
  have part : cells.weight law i ≤ law.real univ := by
    rw [← cells.sum_weights law]
    exact Finset.single_le_sum (fun a _ ↦ cells.weight_nonneg law a) (Finset.mem_univ i)
  have first := (Real.sqrt_le_sqrt (part.trans lawBound)).trans_eq (Real.sqrt_sq mass.2)
  have second := (Real.sqrt_le_sqrt value).trans_eq (Real.sqrt_sq material.2)
  exact mul_le_mul first second (Real.sqrt_nonneg _) mass.2

/-- A shared upper coefficient and derivative order can serve all
three purchasing stages. This rate is fixed using the atlas, primitive
profile and affine covector prices, the mass cap and the overlap rate.
The sole band-change loss is the reserved order. -/
def sampledPrimarySeedRate (count : ForcingSeedRate) (sample shape phase chart : ℝ≥0)
    (N : ℕ) : ForcingSeedRate :=
  count.times ⟨chart*(sample*shape*(1+(2:ℝ≥0)^N*phase)),N⟩

variable [Fintype «ι»]
variable (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ) («λ₀» : (ℕ ⊕ ℕ) → ℝ)
local notation "Lₚ" => site.withMaterialPhases phase «λ₀»
local notation "U₀" => (⟨W₀,sampledPrimaryLabel⟩ : MixedPhysicalWeight Key n M)
variable {m d : ℕ} {K fee : ℝ}
variable (cost : SampledPrimaryCosts cells law pick (G.reweight intensity) wave (site.withMaterialPhases phase «λ₀») m d K fee)

/-- Transfer the native paid velocities of a primary to a single observer and sum
only the occupied modes. The native width and the loss are independent: reading
a table at its paid width introduces no amplitude loss. -/
theorem primary_observed_velocity_of_native_jets (W : MixedPhysicalWeight Key n M)
    (cover : MixedPrimaryCover Lₚ W) (meanZero : W.weight.mean = 0)
    (inWindow : ∀ i, ((Lₚ).chart (cover.source i)).symm '' cover.body i ⊆ site.window (cover.source i))
    (N : ℕ) (v : Pos) (vSmall : (v:ℝ) ≤ 1) (τ : ℝ)
    (count : ForcingSeedRate) (unitCost chart loss : ℝ≥0)
    (countBound : cover.countRate ≤ count.coefficient) (lossBound : (cover.loss:ℝ) ≤ (count.loss:ℝ)*τ)
    (chartBound : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart)
    (native : ∀ i : Fin W.weight.count,
      let e := (Lₚ).chart (cover.source i)
      let T := WeightCarrierTable.integer W.weight W.label ((Lₚ).phase (cover.source i)) ((Lₚ).wavelength (cover.source i))
      let c := site.amplitude^(-(loss:ℝ)*τ)*(unitCost:ℝ)
      ∃ O : Set X, IsOpen O ∧ cover.body i ⊆ O ∧ O ⊆ e.target ∧
        ForcingJet N v O (cover.body i) (fun y ↦ (fullIntegerVelocityOperators T e y (some i)).1) c ∧
        ForcingJet N v O (cover.body i) (fun y ↦ (fullIntegerVelocityOperators T e y (some i)).2) c)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    (Lₚ).observedVelocityWindow W b N v (count.times ⟨chart*unitCost,loss⟩) τ 0 z := by
  classical
  let tab := fun b ↦ WeightCarrierTable.integer W.weight W.label ((Lₚ).phase b) ((Lₚ).wavelength b)
  let h := site.amplitude
  let active := activeIntegerPacketModes (Lₚ).chart cover.source cover.body b z
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
  let c := h^(-(loss:ℝ)*τ)*(unitCost:ℝ)
  let oneFee := (chart:ℝ)*c
  let list : Option (Fin W.weight.count) → ℝ := Option.elim' 0 (fun i ↦ if i ∈ active then oneFee else 0)
  have pos := site.positive
  have hδ : 0 < (Lₚ).δ := Real.rpow_pos_of_pos pos _
  have target : z ∈ ((Lₚ).chart b).target := nativeOuterCutoff_support_in_chart ((Lₚ).atlas.supportCutoff b) _ _ hz
  have observed (i : Fin W.weight.count) (hi : i ∈ active) :
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ForcingJet N v O {z} (fun y ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) y (some i)).1) oneFee ∧
        ForcingJet N v O {z} (fun y ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) y (some i)).2) oneFee := by
    let e := (Lₚ).chart (cover.source i)
    obtain ⟨«D»,opened,body,inChart,jr,ji⟩ := native i
    obtain ⟨p,hp,eqp⟩ := (Finset.mem_filter.mp hi).2
    have htarget := inChart (body hp)
    have hit : ((Lₚ).chart b).symm z ∈ e.source := eqp ▸ e.map_target htarget
    have atP : e (((Lₚ).chart b).symm z) = p := by rw [← eqp]; exact e.right_inv htarget
    have physical := inWindow i ⟨p,hp,eqp⟩
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
    obtain ⟨O,op,mem,re,im⟩ := returnedVelocity_at_observer W site phase «λ₀» (cover.source i) b (some i)
      N v vSmall «D» (cover.body i) opened z target hit T (by exact_mod_cast tr.1)
      (by change e (((Lₚ).chart b).symm z) ∈ «D»; rw [atP]; exact body hp)
      (by change e (((Lₚ).chart b).symm z) ∈ cover.body i; rw [atP]; exact hp)
      (fun j j1 jN ↦ tr.2 site.center site.scale site.smallScale _ _ z hz physical j j1 (by omega))
      c ⟨jr,ji⟩
    have payment : (returnedVelocityChartPrice T N:ℝ)*c ≤ oneFee :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast chartBound) jr.budget.2.1
    exact ⟨O,op,mem,re.increase payment,im.increase payment⟩
  have off (i : Fin W.weight.count) (outside : i ∉ active) :
      ((Lₚ).chart b).symm z ∉ tsupport (W.weight.realField i) ∪ tsupport (W.weight.imagField i) := by
    intro hmem
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmem.elim (fun h ↦ cover.realBody i h) (fun h ↦ cover.imagBody i h)⟩)
  have mean := fullIntegerVelocityOperators_mean (tab b) ((Lₚ).chart b)
    (nativeChart_mem_maximalAtlas ((Lₚ).atlas.smoothChart b) _ _) N v ((Lₚ).chart b).target {z}
    ((Lₚ).chart b).open_target (Set.singleton_subset_iff.2 target) Subset.rfl 0 le_rfl (by
      intro j _ y _
      rw [meanZero]
      change (v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (fun _ : X ↦ (0:Y)) y‖ ≤ 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0:Y),Pi.zero_apply,norm_zero,mul_zero])
  obtain ⟨O,op,mem,ins,paid⟩ := exists_singleton_fullVelocityJetTable (tab b) ((Lₚ).chart b) z target
    N v ((Lₚ).chart b).target ((Lₚ).chart b).open_target target active (fun _ ↦ oneFee) 0 off mean observed
  refine ⟨O,list,op,mem,ins,paid,?_⟩
  have countPaid : count.Pays h (Lₚ).δ τ 0 (active.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,(cover.count b z hz).trans ?_⟩
    have hm := mul_le_mul (by exact_mod_cast countBound :
      (cover.countRate:ℝ) ≤ count.coefficient)
      (Real.rpow_le_rpow_of_exponent_ge pos site.small (by linarith only [lossBound] :
        -(count.loss:ℝ)*τ ≤ -(cover.loss:ℝ))) (Real.rpow_nonneg pos.le _) count.coefficient.2
    change (cover.countRate:ℝ) * (Lₚ).amplitude ^ (-(cover.loss:ℝ)) ≤
      (count.coefficient:ℝ) * h ^ (-(count.loss:ℝ)*τ) at hm
    simpa [ForcingSeedRate.value, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one, neg_zero] using hm
  let word : ForcingSeedRate := ⟨chart*unitCost,loss⟩
  have single : word.Pays h (Lₚ).δ τ 0 oneFee := by
    have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg pos.le _) unitCost.property
    refine ⟨mul_nonneg chart.property hc,?_⟩
    dsimp [word,oneFee,c,ForcingSeedRate.value]
    push_cast
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact le_of_eq (by ring)
  have tot : (∑ i, list i) = (active.card:ℝ)*oneFee := by
    rw [Fintype.sum_option]
    have eq : (∑ i, list (some i)) = ∑ i ∈ active,list (some i) :=
      (Finset.sum_subset (Finset.subset_univ active) (fun i _ hi ↦ by simp [list,hi])).symm
    rw [eq]
    have fixed : (∑ i ∈ active,list (some i)) = ∑ _i ∈ active,oneFee :=
      Finset.sum_congr rfl (fun i hi ↦ by simp [list,hi])
    rw [fixed]
    simp [list,nsmul_eq_mul]
  rw [tot]
  exact countPaid.mul pos hδ single

private theorem sampledPrimary_window_of_width_ratio
    (cover : MixedPrimaryCover Lₚ (cost.components cells law pick G₀ wave).selected)
    (order N : ℕ) (grade : N ≤ order)
    (raw : ∀ i : Fin cells.count, SampledGaussianMaterial ((Lₚ).chart (cover.source i)) (cover.body i)
      (G.realPosition (pick i)) (G.imagPosition (pick i))
      ((Lₚ).phase (cover.source i) (.inl i.val)) («λ₀» (.inl i.val)) order)
    (inWindow : ∀ i, ((Lₚ).chart (cover.source i)).symm '' cover.body i ⊆ site.window (cover.source i))
    (v : Pos) (vSmall : (v:ℝ) ≤ 1) (smallSource : ∀ i, ((raw i).spatial:ℝ) ≤ 1)
    (τ : ℝ) (loss : ℝ≥0)
    (transfer : ∀ i, (max 1 ((v:ℝ)/((raw i).spatial:ℝ)))^N ≤ site.amplitude^(-(loss:ℝ)*τ))
    (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (countBound : cover.countRate ≤ count.coefficient) (lossBound : (cover.loss:ℝ) ≤ (count.loss:ℝ)*τ)
    (sampled : ∀ i, Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i)) ≤ sample)
    (profile : ∀ i, (raw i).profile ≤ shape) (frequency : ∀ i, ‖(raw i).frequency‖ ≤ freq)
    (chartBound : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    (Lₚ).observedVelocityWindow (cost.components cells law pick G₀ wave).selected b N v
      (count.times ⟨chart*(sample*shape*(1+(2:ℝ≥0)^order*freq)),loss⟩) τ 0 z := by
  classical
  let U := U₀
  let tab := fun b ↦ WeightCarrierTable.integer U.weight U.label ((Lₚ).phase b) ((Lₚ).wavelength b)
  let scalar := fun i ↦ Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i))
  let unitCost := (sample:ℝ)*shape*(1+(2:ℝ)^order*freq)
  refine primary_observed_velocity_of_native_jets site phase «λ₀» U cover rfl inWindow N v vSmall τ count
    (sample*shape*(1+(2:ℝ≥0)^order*freq)) chart loss countBound lossBound chartBound ?_ b z hz
  intro i
  let B := raw i
  let e := (Lₚ).chart (cover.source i)
  let k : Key := .inl i.val
  have placed := sampledPrimary_positions_on_material cells law pick G intensity wave i e B.native _ _
    B.realPosition B.imagPosition
  have native := sampled_gaussian_native_velocity i k (tab (cover.source i)) ((Lₚ).phase (cover.source i))
    ((Lₚ).wavelength (cover.source i)) rfl e (nativeChart_mem_maximalAtlas ((Lₚ).atlas.smoothChart _) _ _)
    ((cells.positions law pick G₀).imagSmooth i) order B.spatial (smallSource i) B.width B.native B.normalized
    (cover.body i) B.openNative B.openNormalized B.marked B.target B.center B.frequency B.realShape B.imagShape
    (scalar i) B.profile B.maps B.phase placed.1 placed.2 B.realJets B.imagJets
  let srcFee := |scalar i| * (B.profile:ℝ)*(1+(2:ℝ)^order*‖B.frequency‖)
  let ratio := (max 1 ((v:ℝ)/(B.spatial:ℝ)))^N
  have rr : ForcingJet N v B.native (cover.body i)
      (fun t ↦ (fullIntegerVelocityOperators (tab (cover.source i)) e t (some i)).1) (ratio*srcFee) :=
    native.1.change_width grade Subset.rfl Subset.rfl
  have ii : ForcingJet N v B.native (cover.body i)
      (fun t ↦ (fullIntegerVelocityOperators (tab (cover.source i)) e t (some i)).2) (ratio*srcFee) :=
    native.2.change_width grade Subset.rfl Subset.rfl
  have fy : 0 ≤ scalar i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have cap : srcFee ≤ unitCost := by
    dsimp only [srcFee,unitCost]
    rw [abs_of_nonneg fy]
    exact mul_le_mul (mul_le_mul (sampled i) (by exact_mod_cast profile i) B.profile.2 sample.2)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (frequency i) (by positivity)))
      (by positivity) (by positivity)
  have bound : ratio*srcFee ≤ site.amplitude^(-(loss:ℝ)*τ)*unitCost :=
    mul_le_mul (transfer i) cap native.1.budget.2.1 (Real.rpow_nonneg site.positive.le _)
  have price : ((sample*shape*(1+(2:ℝ≥0)^order*freq):ℝ≥0):ℝ) = unitCost := by
    dsimp only [unitCost]
    push_cast <;> rfl
  refine ⟨B.native,B.openNative,B.marked,B.target,?_,?_⟩
  · simpa only [price] using rr.increase bound
  · simpa only [price] using ii.increase bound

private theorem sampledPrimary_window_within_material_width
    (cover : MixedPrimaryCover Lₚ (cost.components cells law pick G₀ wave).selected)
    (order N : ℕ) (grade : N ≤ order)
    (raw : ∀ i : Fin cells.count, SampledGaussianMaterial ((Lₚ).chart (cover.source i)) (cover.body i)
      (G.realPosition (pick i)) (G.imagPosition (pick i))
      ((Lₚ).phase (cover.source i) (.inl i.val)) («λ₀» (.inl i.val)) order)
    (inWindow : ∀ i, ((Lₚ).chart (cover.source i)).symm '' cover.body i ⊆ site.window (cover.source i))
    (v : Pos) (vSmall : (v:ℝ) ≤ 1) (smallSource : ∀ i, ((raw i).spatial:ℝ) ≤ 1)
    (within : ∀ i, (v:ℝ) ≤ ((raw i).spatial:ℝ)) (τ : ℝ)
    (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (countBound : cover.countRate ≤ count.coefficient) (lossBound : (cover.loss:ℝ) ≤ (count.loss:ℝ)*τ)
    (sampled : ∀ i, Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i)) ≤ sample)
    (profile : ∀ i, (raw i).profile ≤ shape) (frequency : ∀ i, ‖(raw i).frequency‖ ≤ freq)
    (chartBound : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    (Lₚ).observedVelocityWindow (cost.components cells law pick G₀ wave).selected b N v
      (count.times (ForcingSeedRate.fixed (chart*(sample*shape*(1+(2:ℝ≥0)^order*freq))))) τ 0 z := by
  refine sampledPrimary_window_of_width_ratio cells law pick G intensity wave site phase «λ₀» cost cover
    order N grade raw inWindow v vSmall smallSource τ 0 ?_ count sample shape freq chart countBound lossBound
    sampled profile frequency chartBound b z hz
  intro i
  have ratio : (v:ℝ)/((raw i).spatial:ℝ) ≤ 1 := (div_le_one (raw i).spatial.property).2 (within i)
  simp [max_eq_left ratio]

/-- At the material radius of the selected Gaussian, the affine wavelength is
its square and the width conversion costs one at every derivative order. Only
the overlap count contributes an amplitude loss. -/
theorem sampledPrimary_observed_velocity_at_material_width
    (cover : MixedPrimaryCover Lₚ (cost.components cells law pick G₀ wave).selected)
    (order N : ℕ) (grade : N ≤ order)
    (raw : ∀ i : Fin cells.count, SampledGaussianMaterial ((Lₚ).chart (cover.source i)) (cover.body i)
      (G.realPosition (pick i)) (G.imagPosition (pick i))
      ((Lₚ).phase (cover.source i) (.inl i.val)) («λ₀» (.inl i.val)) order)
    (inWindow : ∀ i, ((Lₚ).chart (cover.source i)).symm '' cover.body i ⊆ site.window (cover.source i))
    (v : Pos) (vSmall : (v:ℝ) ≤ 1) (sameWidth : ∀ i, (raw i).spatial = v) (τ : ℝ)
    (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (countBound : cover.countRate ≤ count.coefficient) (lossBound : (cover.loss:ℝ) ≤ (count.loss:ℝ)*τ)
    (sampled : ∀ i, Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i)) ≤ sample)
    (profile : ∀ i, (raw i).profile ≤ shape) (frequency : ∀ i, ‖(raw i).frequency‖ ≤ freq)
    (chartBound : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    (Lₚ).observedVelocityWindow (cost.components cells law pick G₀ wave).selected b N v
      (count.times (ForcingSeedRate.fixed (chart*(sample*shape*(1+(2:ℝ≥0)^order*freq))))) τ 0 z := by
  exact sampledPrimary_window_within_material_width cells law pick G intensity wave site phase «λ₀» cost cover
    order N grade raw inWindow v vSmall (fun i ↦ by rw [sameWidth i]; exact vSmall)
    (fun i ↦ by simp only [sameWidth i,le_refl]) τ count sample shape freq chart countBound lossBound
    sampled profile frequency chartBound b z hz

/-- A fine-band observer lies inside the paid spatial radius of every selected
Gaussian from either band. Only the original count loss enters its velocity price. -/
theorem sampledPrimary_observed_velocity_at_fine_band
    (cover : MixedPrimaryCover Lₚ (cost.components cells law pick G₀ wave).selected)
    (order N : ℕ) (grade : N ≤ order)
    (raw : ∀ i : Fin cells.count, SampledGaussianMaterial ((Lₚ).chart (cover.source i)) (cover.body i)
      (G.realPosition (pick i)) (G.imagPosition (pick i))
      ((Lₚ).phase (cover.source i) (.inl i.val)) («λ₀» (.inl i.val)) order)
    (inWindow : ∀ i, ((Lₚ).chart (cover.source i)).symm '' cover.body i ⊆ site.window (cover.source i))
    (a β : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (x : Fin cells.count → ℝ)
    (radii : ∀ i, ((raw i).spatial:ℝ) = Real.sqrt (site.amplitude^(x i)))
    (bands : ∀ i, x i = a ∨ x i = a+2*β) (τ : ℝ)
    (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (countBound : cover.countRate ≤ count.coefficient) (lossBound : (cover.loss:ℝ) ≤ (count.loss:ℝ)*τ)
    (sampled : ∀ i, Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i)) ≤ sample)
    (profile : ∀ i, (raw i).profile ≤ shape) (frequency : ∀ i, ‖(raw i).frequency‖ ≤ freq)
    (chartBound : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    let v : Pos := ⟨Real.sqrt (site.amplitude^(a+2*β)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (Lₚ).observedVelocityWindow (cost.components cells law pick G₀ wave).selected b N v
      (count.times (ForcingSeedRate.fixed (chart*(sample*shape*(1+(2:ℝ≥0)^order*freq))))) τ 0 z := by
  intro v
  have fineNonneg : 0 ≤ a+2*β := by linarith
  have small : (v:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small fineNonneg)).trans_eq Real.sqrt_one
  have sourceSmall (i : Fin cells.count) : ((raw i).spatial:ℝ) ≤ 1 := by
    have nonneg : 0 ≤ x i := by rcases bands i with h | h <;> rw [h] <;> assumption
    rw [radii i]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small nonneg)).trans_eq Real.sqrt_one
  have within (i : Fin cells.count) : (v:ℝ) ≤ ((raw i).spatial:ℝ) := by
    have le : x i ≤ a+2*β := by rcases bands i with h | h <;> rw [h] <;> linarith
    rw [radii i]
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small le)
  exact sampledPrimary_window_within_material_width cells law pick G intensity wave site phase «λ₀» cost cover
    order N grade raw inWindow v small sourceSmall within τ count sample shape freq chart countBound lossBound
    sampled profile frequency chartBound b z hz

/-- Produce the primary window at the receiver's spatial width. The
mode, its material register and its body all belong to the actual
selected quadrature. Only occupied bodies enter the sum. The
numerical caps may all have been chosen at a higher reserved order. -/
theorem sampledPrimary_observed_velocity_window
    (cover : MixedPrimaryCover Lₚ (cost.components cells law pick G₀ wave).selected)
    (order N : ℕ) (grade : N ≤ order)
    (raw : ∀ i : Fin cells.count, SampledGaussianMaterial ((Lₚ).chart (cover.source i)) (cover.body i)
      (G.realPosition (pick i)) (G.imagPosition (pick i))
      ((Lₚ).phase (cover.source i) (.inl i.val)) («λ₀» (.inl i.val)) order)
    (inWindow : ∀ i, ((Lₚ).chart (cover.source i)).symm '' cover.body i ⊆ site.window (cover.source i))
    (a β η : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (x : Fin cells.count → ℝ) (radii : ∀ i, ((raw i).spatial:ℝ) = Real.sqrt (site.amplitude^(x i)))
    (bands : ∀ i, x i = a ∨ x i = a+2*β) (y : ℝ) (receiver : y = a ∨ y = a+2*β)
    (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (countBound : cover.countRate ≤ count.coefficient) (lossBound : (cover.loss:ℝ) ≤ (count.loss:ℝ)*(β+η))
    (sampled : ∀ i, Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i)) ≤ sample)
    (profile : ∀ i, (raw i).profile ≤ shape) (frequency : ∀ i, ‖(raw i).frequency‖ ≤ freq)
    (chartBound : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (Lₚ).observedVelocityWindow (cost.components cells law pick G₀ wave).selected b N v
      (sampledPrimarySeedRate count sample shape freq chart order) (β+η) 0 z := by
  let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  have smallRadius (q : ℝ) (hq : q = a ∨ q = a+2*β) : Real.sqrt (site.amplitude^q) ≤ 1 := by
    have q0 : 0 ≤ q := by rcases hq with rfl | rfl <;> linarith
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small q0)).trans_eq Real.sqrt_one
  classical
  by_cases sharp : y = a+2*β ∨ ∀ i, (raw i).spatial = v
  · have window : (Lₚ).observedVelocityWindow (cost.components cells law pick G₀ wave).selected b N v
        (count.times (ForcingSeedRate.fixed (chart*(sample*shape*(1+(2:ℝ≥0)^order*freq))))) (β+η) 0 z := by
      rcases sharp with fine | same
      · subst y
        exact sampledPrimary_observed_velocity_at_fine_band cells law pick G intensity wave site phase «λ₀» cost
          cover order N grade raw inWindow a β ha hβ x radii bands (β+η) count sample shape freq chart
          countBound lossBound sampled profile frequency chartBound b z hz
      · exact sampledPrimary_observed_velocity_at_material_width cells law pick G intensity wave site phase «λ₀» cost
          cover order N grade raw inWindow v (smallRadius y receiver) same (β+η) count sample shape freq chart
          countBound lossBound sampled profile frequency chartBound b z hz
    obtain ⟨O,prices,opened,here,target,table,paid⟩ := window
    refine ⟨O,prices,opened,here,target,table,paid.1,paid.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Real.rpow_pos_of_pos site.positive _).le _)
    apply mul_le_mul_of_nonneg_left _ (count.coefficient*(chart*(sample*shape*(1+(2:ℝ≥0)^order*freq)))).property
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    change -((count.loss+(order:ℝ≥0):ℝ≥0):ℝ)*(β+η) ≤ -((count.loss+0:ℝ≥0):ℝ)*(β+η)
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg order : (0:ℝ) ≤ order) (add_nonneg hβ hη)]
  ·
    refine sampledPrimary_window_of_width_ratio cells law pick G intensity wave site phase «λ₀» cost cover
      order N grade raw inWindow v (smallRadius y receiver) (fun i ↦ (radii i).le.trans (smallRadius _ (bands i)))
      (β+η) order ?_ count sample shape freq chart countBound lossBound sampled profile frequency chartBound b z hz
    intro i
    change (max 1 (Real.sqrt (site.amplitude^y)/((raw i).spatial:ℝ)))^N ≤ _
    rw [radii i]
    apply (forcingSeed_width_ratio site.positive site.small hβ hη (bands i) receiver N).trans
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    have le : (N:ℝ) ≤ order := by exact_mod_cast grade
    change -(order:ℝ)*(β+η) ≤ -(N:ℝ)*(β+η)
    nlinarith [mul_le_mul_of_nonneg_right le (add_nonneg hβ hη)]

end Chosen


/-- Leave the actual sampler and exponent book untouched. The last
already reserved pitch absorbs the fixed mass/chart coefficient of the
same returned field. -/
theorem buy_returned_primary_velocity_entry (count : ForcingSeedRate)
    (unitCost chart : ℝ≥0) (book : ForcingSeedRate) (N : ℕ) (one:1≤N)
    (τ : ℝ) (positive:0<τ) (coefficient:0<book.coefficient)
    (loss : count.loss+(N:ℝ≥0)≤book.loss) :
    ∃ entry:Pos, (entry:ℝ)≤1 ∧ ∀ h δ:ℝ,0<h→h≤(entry:ℝ)→
      (count.times ⟨chart*unitCost,((N-1:ℕ):ℝ≥0)⟩).value h δ τ 0 ≤ book.value h δ τ 0 := by
  let C:ℝ := (count.coefficient:ℝ)*((chart:ℝ)*(unitCost:ℝ))
  have cn:0≤C := by positivity
  let cut := fixedSourceThreshold C τ (book.coefficient:ℝ)
  have coeff : 0<(book.coefficient:ℝ) := by exact_mod_cast coefficient
  have paid := fixedSourceThreshold_spec cn positive coeff
  refine ⟨⟨cut,paid.1⟩,paid.2.1.le,?_⟩
  intro h δ hp entered
  have h1:h≤1:=entered.trans paid.2.1.le
  have cost : C*h^τ≤(book.coefficient:ℝ) := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      paid.2.2 h 1 hp entered zero_lt_one le_rfl 1 le_rfl C cn le_rfl
  have cast : ((N-1:ℕ):ℝ)+1=(N:ℝ) := by exact_mod_cast (Nat.sub_add_cancel one)
  have bigger := (NNReal.coe_le_coe.mpr loss : ((count.loss+(N:ℝ≥0):ℝ≥0):ℝ)≤book.loss)
  push_cast at bigger
  have reprice : -((book.loss:ℝ)*τ)≤-((count.loss:ℝ)+((N-1:ℕ):ℝ))*τ-τ := by
    have add : (count.loss:ℝ)+((N-1:ℕ):ℝ)+1≤(book.loss:ℝ) := by linarith only [cast,bigger]
    linarith only [mul_le_mul_of_nonneg_right add positive.le]
  simp only [ForcingSeedRate.value,ForcingSeedRate.times,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,
    Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  change C*h^(-((count.loss:ℝ)+((N-1:ℕ):ℝ))*τ) ≤ (book.coefficient:ℝ)*h^(-(book.loss:ℝ)*τ)
  calc
    _=(C*h^τ)*h^(-((count.loss:ℝ)+((N-1:ℕ):ℝ))*τ-τ):=by
      rw [mul_assoc,←Real.rpow_add hp]
      congr 2 <;> ring
    _≤_:=mul_le_mul cost (Real.rpow_le_rpow_of_exponent_ge hp h1 (by simpa only [neg_mul] using reprice))
      (Real.rpow_nonneg hp.le _) book.coefficient.property

/-- Charge the original width of each slot of the full scheduled
return. A common observation width is paid by the actual scale ratio
for that slot, not by reading the velocities of an earlier unweighted band. -/
theorem returned_primary_velocity_on_scheduled_charged_bands [Fintype «ι»]
    (site : Site) (phase : Key→M→ℝ) (wave : Key→ℝ)
    (U : MixedPhysicalWeight Key n M) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (zero : U.weight.mean=0)
    (window : ∀a, (site.chart (cover.source a)).symm '' cover.body a⊆site.window (cover.source a))
    (N : ℕ) (grade:4≤N) (stage : ℕ) (par:PhysicalFeedbackParameters n stage)
    (meshLoss:(n:ℝ)*par.β≤par.η) (pitch:par.β≤par.η)
    (count : ForcingSeedRate) (unitCost chart : ℝ≥0) (book : ForcingSeedRate)
    (coefficient:0<book.coefficient) (loss : count.loss+(N:ℝ≥0)≤book.loss)
    (entered : site.amplitude ≤ ((buy_returned_primary_velocity_entry count unitCost chart book N
      (by omega) (par.β+par.η) (add_pos par.beta_pos par.eta_pos) coefficient loss).choose:ℝ))
    (many : cover.countRate≤count.coefficient)
    (charge : (cover.loss:ℝ)≤(count.loss:ℝ)*(par.β+par.η))
    (transfer : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N≤chart)
    (d : Fin U.weight.count→Pos) (x : Fin U.weight.count→ℝ)
    (bands:∀a,blockExponent stage≤x a ∧ x a≤blockExponent stage+2*par.β)
    (wider : ∀a,Real.sqrt (site.amplitude^(x a))≤(d a:ℝ))
    (rows : ∀a:Fin U.weight.count,
      let L := site.withMaterialPhases phase wave
      let e := L.chart (cover.source a)
      let tab := WeightCarrierTable.integer U.weight U.label (L.phase (cover.source a)) (L.wavelength (cover.source a))
      ∃ O:Set X,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
        ForcingJet N (d a) O (cover.body a) (fun y=>(fullIntegerVelocityOperators tab e y (some a)).1)
          ((unitCost:ℝ)*site.amplitude^(-((n:ℝ)*par.β+par.η))) ∧
        ForcingJet N (d a) O (cover.body a) (fun y=>(fullIntegerVelocityOperators tab e y (some a)).2)
          ((unitCost:ℝ)*site.amplitude^(-((n:ℝ)*par.β+par.η)))) :
    ∀ y:ℝ, (y=blockExponent stage ∨ y=blockExponent stage+2*par.β) →
    ∀ o z,z∈site.obs o →
      let v:Pos:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (site.withMaterialPhases phase wave).observedVelocityWindow U o N v book (par.β+par.η) 0 z := by
  intro y received o z hz v
  let h:=site.amplitude
  let τ:=par.β+par.η
  let p:ℝ≥0:=((N-1:ℕ):ℝ≥0)
  have nonneg : 0≤y := by
    rcases received with rfl|rfl <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have vOne:(v:ℝ)≤1:=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small nonneg)).trans_eq Real.sqrt_one
  have reserve : (N:ℝ)*par.β+(n:ℝ)*par.β+par.η≤(p:ℝ)*τ := by
    have cast : ((N-1:ℕ):ℝ)+1=(N:ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (show 1≤N by omega))
    have high : (4:ℝ)≤N := by exact_mod_cast grade
    have extra : 0≤((N:ℝ)-4)*par.η := mul_nonneg (sub_nonneg.mpr high) par.eta_pos.le
    change _ ≤ ((N-1:ℕ):ℝ)*(par.β+par.η)
    nlinarith only [cast,extra,meshLoss,pitch]
  have native : ∀ a:Fin U.weight.count,
      let L:=site.withMaterialPhases phase wave
      let e:=L.chart (cover.source a)
      let T:=WeightCarrierTable.integer U.weight U.label (L.phase (cover.source a)) (L.wavelength (cover.source a))
      let fee:=h^(-(p:ℝ)*τ)*(unitCost:ℝ)
      ∃ O:Set X,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
        ForcingJet N v O (cover.body a) (fun y=>(fullIntegerVelocityOperators T e y (some a)).1) fee ∧
        ForcingJet N v O (cover.body a) (fun y=>(fullIntegerVelocityOperators T e y (some a)).2) fee := by
    intro a
    obtain ⟨O,op,body,inside,re,im⟩:=rows a
    have rough : (max 1 ((v:ℝ)/(d a:ℝ)))^N≤h^(-(N:ℝ)*par.β) := by
      have ds : 0<Real.sqrt (h^(x a)):=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
      have ratio : (v:ℝ)/(d a:ℝ)≤(v:ℝ)/Real.sqrt (h^(x a)) :=
        div_le_div_of_nonneg_left v.property.le ds (wider a)
      have yLow : blockExponent stage≤y := by
        rcases received with eq|eq
        · rw [eq]
        · rw [eq]
          exact le_add_of_nonneg_right (mul_nonneg (by norm_num) par.beta_pos.le)
      have unitRatio : (v:ℝ)/Real.sqrt (h^(x a))≤h^(-par.β) := by
        change Real.sqrt (h^y)/Real.sqrt (h^(x a))≤_
        rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul site.positive.le,
          ←Real.rpow_mul site.positive.le,←Real.rpow_sub site.positive]
        exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [yLow,(bands a).2])
      have unitFloor : (1:ℝ)≤h^(-par.β) := by
        simpa only [Real.rpow_zero] using
          (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr par.beta_pos.le))
      calc
        _≤(h^(-par.β))^N:=pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
          (max_le unitFloor (ratio.trans unitRatio)) _
        _=h^(-(N:ℝ)*par.β):=by rw [←Real.rpow_mul_natCast site.positive.le]; congr 1 <;> ring
    have stretched : (max 1 ((v:ℝ)/(d a:ℝ)))^N*((unitCost:ℝ)*h^(-((n:ℝ)*par.β+par.η)))≤
        h^(-(p:ℝ)*τ)*(unitCost:ℝ) := by
      calc
        _≤h^(-(N:ℝ)*par.β)*((unitCost:ℝ)*h^(-((n:ℝ)*par.β+par.η))):=
          mul_le_mul_of_nonneg_right rough re.budget.2.1
        _=(h^(-(N:ℝ)*par.β+(-((n:ℝ)*par.β+par.η))))*(unitCost:ℝ):=by
          rw [Real.rpow_add site.positive]
          ring
        _≤_:=mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [reserve])) unitCost.property
    exact ⟨O,op,body,inside,(re.change_width le_rfl Subset.rfl Subset.rfl).increase stretched,
      (im.change_width le_rfl Subset.rfl Subset.rfl).increase stretched⟩
  obtain ⟨O,fees,op,mem,window₀,table,price⟩ :=
    primary_observed_velocity_of_native_jets site phase wave U cover zero window
      N v vOne τ count unitCost chart p many charge transfer native o z hz
  have rem := (buy_returned_primary_velocity_entry count unitCost chart book N
    (by omega) τ (add_pos par.beta_pos par.eta_pos) coefficient loss).choose_spec.2
      h site.δ site.positive entered
  exact ⟨O,fees,op,mem,window₀,table,price.nonneg,price.bound.trans rem⟩

/-- The full velocity bill is evaluated for the actual returned mode, not
the old Gaussian. The source-order read includes both bands. The only
additional scalar loss is the original occupancy and spectral cost. -/
theorem returned_primary_velocity_on_charged_bands [Fintype «ι»]
    (site : Site) (phase : Key→M→ℝ) (wave : Key→ℝ)
    (U : MixedPhysicalWeight Key n M) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (zero : U.weight.mean=0)
    (window : ∀a, (site.chart (cover.source a)).symm '' cover.body a⊆site.window (cover.source a))
    (N : ℕ) (grade:4≤N) (stage : ℕ) (par:PhysicalFeedbackParameters n stage)
    (meshLoss:(n:ℝ)*par.β≤par.η) (pitch:par.β≤par.η)
    (count : ForcingSeedRate) (unitCost chart : ℝ≥0) (book : ForcingSeedRate)
    (coefficient:0<book.coefficient) (loss : count.loss+(N:ℝ≥0)≤book.loss)
    (entered : site.amplitude ≤ ((buy_returned_primary_velocity_entry count unitCost chart book N
      (by omega) (par.β+par.η) (add_pos par.beta_pos par.eta_pos) coefficient loss).choose:ℝ))
    (many : cover.countRate≤count.coefficient)
    (charge : (cover.loss:ℝ)≤(count.loss:ℝ)*(par.β+par.η))
    (transfer : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N≤chart)
    (d : Pos) (x : ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (wider : Real.sqrt (site.amplitude^x)≤(d:ℝ))
    (rows : ∀a:Fin U.weight.count,
      let L := site.withMaterialPhases phase wave
      let e := L.chart (cover.source a)
      let tab := WeightCarrierTable.integer U.weight U.label (L.phase (cover.source a)) (L.wavelength (cover.source a))
      ∃ O:Set X,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
        ForcingJet N d O (cover.body a) (fun y=>(fullIntegerVelocityOperators tab e y (some a)).1)
          ((unitCost:ℝ)*site.amplitude^(-((n:ℝ)*par.β+par.η))) ∧
        ForcingJet N d O (cover.body a) (fun y=>(fullIntegerVelocityOperators tab e y (some a)).2)
          ((unitCost:ℝ)*site.amplitude^(-((n:ℝ)*par.β+par.η)))) :
    ∀ y:ℝ, (y=blockExponent stage ∨ y=blockExponent stage+2*par.β) →
    ∀ o z,z∈site.obs o →
      let v:Pos:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (site.withMaterialPhases phase wave).observedVelocityWindow U o N v book (par.β+par.η) 0 z := by
  have range : blockExponent stage≤x ∧ x≤blockExponent stage+2*par.β := by
    have nonneg := mul_nonneg (by norm_num : (0:ℝ)≤2) par.beta_pos.le
    rcases band with eq|eq <;> rw [eq] <;> linarith only [nonneg]
  exact returned_primary_velocity_on_scheduled_charged_bands site phase wave U cover zero window
    N grade stage par meshLoss pitch count unitCost chart book coefficient loss entered many charge transfer
    (fun _=>d) (fun _=>x) (fun _=>range) (fun _=>wider) rows


#print axioms buy_returned_primary_velocity_entry
#print axioms returned_primary_velocity_on_scheduled_charged_bands
#print axioms returned_primary_velocity_on_charged_bands

#print axioms primary_finite_profile_jet
#print axioms gaussianPrimary_positionAmplitude_slow
#print axioms sampled_gaussian_native_velocity
#print axioms primary_observed_velocity_of_native_jets
#print axioms sampledPrimary_observed_velocity_at_material_width
#print axioms sampledPrimary_observed_velocity_at_fine_band
#print axioms sampledPrimary_observed_velocity_window

end CriticalEmbedding.Convergence
end

