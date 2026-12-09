import CriticalEmbedding.Convergence.PhysicalIntegerHomogeneity

/-! Unit-source procurement for the same real/imaginary integer packet.
The adjugate bounds are chosen for unit forcing. Finite grade aggregation
takes place before choosing a physical width, determinant or source field. -/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers Endpoint Smoothing Installation NewBatch09
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev integerUnitDualSeminorm (n : ℕ) : SeminormedAddCommGroup (Eu n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Eu n) (F := ℝ)

attribute [local instance 2300] integerUnitDualSeminorm

private abbrev integerUnitFormSeminorm (n : ℕ) : SeminormedAddCommGroup (Eu n →L[ℝ] Eu n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Eu n) (F := Eu n →L[ℝ] ℝ)

attribute [local instance 2300] integerUnitFormSeminorm

open GlobalEmbedding.Continuation in
/-- The two quadratures of a single character pay the same native price from
the slow envelope jets. The sampled fields are the actual placed fields. -/
theorem nativePacketBounds_of_trig_envelopes {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
    (e : OpenPartialHomeomorph M (Eu n)) (Ω : Set (Eu n)) (hΩ : IsOpen Ω)
    {z : Eu n} (hz : z ∈ Ω) (target : z ∈ e.target) (g : ℕ)
    (ψ : Eu n → ℝ) (P Q : Eu n → Eu (criticalDim n))
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hP : ContDiffOn ℝ ∞ P Ω) (hQ : ContDiffOn ℝ ∞ Q Ω)
    {w ell phaseCost p q : ℝ} (hw : 0 < w) (fit : w ≤ ell) (small : ell ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (phase : ∀ i < g+1, ell^i * ‖iteratedFDeriv ℝ (i+1) ψ z‖ ≤ phaseCost)
    (realSlow : ∀ i ≤ g+1, ell^i * ‖iteratedFDeriv ℝ i P z‖ ≤ p)
    (imagSlow : ∀ i ≤ g+1, ell^i * ‖iteratedFDeriv ℝ i Q z‖ ≤ q)
    (U V : M → Eu (criticalDim n))
    (realGerm : U ∘ (e.symm : Eu n → M) =ᶠ[𝓝 z]
      actualTrigModulation false ψ w P - actualTrigModulation true ψ w Q)
    (imagGerm : V ∘ (e.symm : Eu n → M) =ᶠ[𝓝 z]
      actualTrigModulation true ψ w P + actualTrigModulation false ψ w Q) :
    let A := euclideanTargetCoordinateCost (criticalDim n) * incrementsFastMultiplierConstant (g+1) phaseCost * (p+q)
    ∀ δ : ℝ, 0 ≤ δ →
      NativePacketBound e z g δ U (integerModeNativePrice w δ g A (A/w)) ∧
      NativePacketBound e z g δ V (integerModeNativePrice w δ g A (A/w)) := by
  intro A δ hδ
  let modulate := fun (s : Bool) (T : Eu n → Eu (criticalDim n)) ↦ actualTrigModulation s ψ w T
  have reg (s : Bool) (T : Eu n → Eu (criticalDim n)) (hT : ContDiffOn ℝ ∞ T Ω) (d : ℕ) :
      ContDiffAt ℝ d (modulate s T) z :=
    ((actualTrigModulation_contDiffOn s ψ w T Ω hψ hT).contDiffAt (hΩ.mem_nhds hz)).of_le (by simp)
  have fast (s : Bool) (T : Eu n → Eu (criticalDim n)) (hT : ContDiffOn ℝ ∞ T Ω)
      (c : ℝ) (hc : 0 ≤ c) (slow : ∀ i ≤ g+1, ell^i * ‖iteratedFDeriv ℝ i T z‖ ≤ c)
      (d : ℕ) (hd : d ≤ g+1) :
      w^d * ‖iteratedFDeriv ℝ d (modulate s T) z‖ ≤
        euclideanTargetCoordinateCost (criticalDim n) * incrementsFastMultiplierConstant (g+1) phaseCost * c :=
    actualTrigModulation_weighted_jet_bound s (g+1) d hd Ω hΩ ψ T hψ hT z hz
      w ell phaseCost c hw fit small hc phase slow
  have native (W : M → Eu (criticalDim n)) (T : Eu n → Eu (criticalDim n))
      (same : W ∘ (e.symm : Eu n → M) =ᶠ[𝓝 z] T)
      (paid : ∀ d ≤ g+1, w^d * ‖iteratedFDeriv ℝ d T z‖ ≤ A) :
      NativePacketBound e z g δ W (integerModeNativePrice w δ g A (A/w)) := by
    apply nativePacketBound_of_integer_mode e z target W T same hw hδ g
    · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid 0 (Nat.zero_le _)
    · intro i hi
      rw [norm_iteratedFDeriv_fderiv,le_div_iff₀ hw]
      calc
        _ = w^(i+1) * ‖iteratedFDeriv ℝ (i+1) T z‖ := by rw [pow_succ]; ring
        _ ≤ A := paid (i+1) (Nat.succ_le_succ hi)
  constructor
  · apply native U (modulate false P - modulate true Q) realGerm
    intro d hd
    rw [iteratedFDeriv_sub_apply (reg false P hP d) (reg true Q hQ d)]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hw.le d)).trans
    simpa only [A,mul_add] using
      add_le_add (fast false P hP p hp realSlow d hd) (fast true Q hQ q hq imagSlow d hd)
  · apply native V (modulate true P + modulate false Q) imagGerm
    intro d hd
    rw [iteratedFDeriv_add_apply (reg true P hP d) (reg false Q hQ d)]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hw.le d)).trans
    simpa only [A,mul_add] using
      add_le_add (fast true P hP p hp realSlow d hd) (fast false Q hQ q hq imagSlow d hd)

/-- Increase the three prices on the same placed pair. The original
position maps, exterior support and exact metric equation are retained. -/
def repricePlacedIntegerMode {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold 𝓘(ℝ,Eu n) ∞ M] {G : M → Eu (criticalDim n)} {e : OpenPartialHomeomorph M (Eu n)}
    {Ω Z K : Set (Eu n)} {μ w : ℝ} {g : ℕ} {v t a v' t' a' : ℝ}
    {carrier : Eu n → ℂ} {principal transport : Eu n → Eu n → Eu n → ℂ}
    {UR UI : Eu n → Eu (criticalDim n)}
    (Q : PlacedIntegerMode G e Ω Z K μ w g v t a carrier principal transport UR UI)
    (hv : v ≤ v') (ht : t ≤ t') (ha : a ≤ a') :
    PlacedIntegerMode G e Ω Z K μ w g v' t' a' carrier principal transport UR UI := by
  refine ⟨Q.mode,Q.realPlacement,Q.imagPlacement,Q.imagSmooth,Q.realSupport,Q.imagSupport,?_,
    Q.transportRegular,?_,Q.metric⟩
  · intro δ hδ z hz
    have wc : 0 ≤ integerModeWidthCost w δ g := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have bigger : integerModeNativePrice w δ g v t ≤ integerModeNativePrice w δ g v' t' :=
      max_le_max hv (mul_le_mul_of_nonneg_left ht wc)
    have mono {F : M → Eu (criticalDim n)} (bound : NativePacketBound e z g δ F (integerModeNativePrice w δ g v t)) :
        NativePacketBound e z g δ F (integerModeNativePrice w δ g v' t') :=
      ⟨bound.1.trans bigger,fun i hi ↦ (bound.2 i hi).trans bigger⟩
    exact ⟨mono (Q.sampled δ hδ z hz).1,mono (Q.sampled δ hδ z hz).2⟩
  · intro δ hδ p q i hi z hz
    have wc : 0 ≤ integerModeWidthCost w δ g := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    exact (Q.transportBound δ hδ p q i hi z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha wc) (mul_nonneg (norm_nonneg p) (norm_nonneg q)))

/-- The tangent and normal pieces of the position and the slow correction
in the transport are three precomputed real coefficients. They may share
a single positive price at every width and physical slope. -/
theorem integerUnit_raw_prices {μ w ell Δ fast CT Cnor modulated Ct P : ℝ}
    (hw : 0 < w) (hell : 0 < ell) (hΔ : 0 < Δ)
    (tan : fast*CT ≤ P) (normal : fast*Cnor ≤ P) (error : modulated*Ct ≤ P) :
    fast*(|μ| *w*CT+Cnor)/Δ ≤ integerReturnRawValue μ w Δ 1 P P 1 ∧
    fast*(|μ| *w*CT+Cnor)/(w*Δ) ≤ integerReturnRawVelocity μ w Δ 1 P P 1 ∧
    modulated*w*Ct/(ell*Δ) ≤ integerReturnRawError w ell Δ 1 P 1 := by
  have common : fast*(|μ| *w*CT+Cnor) ≤ |μ| *w*P+P := calc
    _ = |μ| *w*(fast*CT)+fast*Cnor := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left tan (mul_nonneg (abs_nonneg _) hw.le)) normal
  refine ⟨?_,?_,?_⟩
  · simpa only [integerReturnRawValue,mul_one,one_mul] using div_le_div_of_nonneg_right common hΔ.le
  · simpa only [integerReturnRawVelocity,mul_one,one_mul] using
      div_le_div_of_nonneg_right common (mul_nonneg hw.le hΔ.le)
  · simpa only [integerReturnRawError,mul_one,one_mul,show modulated*w*Ct = w*(modulated*Ct) by ring] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left error hw.le) (mul_nonneg hell.le hΔ.le)

/-- The exact unit-source call on the actual chart. The coefficient is
fixed before ell, Δ, the word, its reference map and its stress-dual input.
The frame and right inverse are evaluated using the same supplied metric H. -/
def IntegerPricedPlacement {«ι» J S F Nₘ : Type*} {n k : ℕ}
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ] [IsManifold 𝓘(ℝ,Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (g : ℕ) (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ price sourceSize : ℝ) : Prop :=
    let N := g+1
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : «ι» →₀ ℤ) (φ : «ι» → Eu n → ℝ) (wavelength : «ι» → ℝ) (w : ℝ),
    0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (Fstar : Nₘ → Eu (criticalDim n)) (e : OpenPartialHomeomorph Nₘ (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ Fstar →
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ Nₘ → Ω ⊆ e.target →
    let G := Fstar ∘ (e.symm : Eu n → Nₘ)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k)
      (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k),
    μ ≠ 0 → (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    (∀ y ∈ Ω, ∀ q : Eu k, frame y (strength y q) ∈
      (LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    ∀ K : Set (Eu n), IsCompact K → K ⊆ Ω →
    ∀ T : (Eu n → StrongDual ℝ S) × (Eu n → StrongDual ℝ S), IntegerReturnInput Ω Z K ell N sourceSize T →
    let C := integerReturnCovectors B mixed T
    let carrier := fun y : Eu n ↦ ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let envelope := integerCarrierEnvelopes j ξ H B frame strength G μ w T
    let positions := integerModulatedPositions carrier envelope.1 envelope.2
    Nonempty (PlacedIntegerMode Fstar e Ω Z K μ w g (integerReturnRawValue μ w Δ 1 price price sourceSize)
      (integerReturnRawVelocity μ w Δ 1 price price sourceSize) (integerReturnRawError w ell Δ 1 price sourceSize)
      carrier (integerReturnPrincipal j T) (integerPacketLC Fstar e C.1 C.2) positions.1 positions.2)

abbrev IntegerUnitPlacement {«ι» J S F Nₘ : Type*} {n k : ℕ}
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ] [IsManifold 𝓘(ℝ,Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (g : ℕ) (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ price : ℝ) : Prop :=
  IntegerPricedPlacement («ι» := «ι») (Nₘ := Nₘ) (k := k) j β u g P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ price 1

set_option maxHeartbeats 1500000 in
/-- All coefficients for a fixed grade are selected by the mixed solver
at T₀ = 1. The same adjugate prices therefore work for every normalized
source in every later physical window satisfying the displayed raw bounds. -/
theorem exists_integerUnitPlacement_price {«ι» J S F Nₘ : Type*} {n k : ℕ}
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ] [IsManifold 𝓘(ℝ,Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (g : ℕ) (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ base : ℝ, 0 ≤ base ∧ ∀ price ≥ base,
      IntegerUnitPlacement («ι» := «ι») (Nₘ := Nₘ) (k := k) j β u g P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ price := by
  classical
  obtain ⟨shape,errShape,_,_,select⟩ :=
    exists_priced_placed_integer_mode («ι» := «ι») (J := J) (F := F) (k := k) (Nₘ := Nₘ) j
  obtain ⟨adj,errAdj,_,_,_,book⟩ := select β u g P₀ P₁ R₀ V R_B 1 F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR
    zero_le_one hF hE hcG hG₀
  let N := g+1
  let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
  let K₀ := 4*Kj*P₀
  let M := 4*Kj*P₁+shape*R₀
  let Merr := 4*Kj*P₁+errShape*R₀
  let W := ∑ l, ‖β l‖
  let Lerr := W*(Fintype.card J : ℝ)*errAdj*V
  let berr := max Lerr (R_B*(K₀*Lerr+1))
  let Terr := (2:ℝ)^N*GlobalEmbedding.Continuation.slowInverseMajorant 1 (berr*Merr) N * berr * 1
  let Γ := GlobalEmbedding.Continuation.actualConnectionSlowConstant g cG G₀ G₀
  let Ct := 2*(1+(2:ℝ)^g*Γ)*Terr
  let modulated := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost 1 *
    GlobalEmbedding.Paper.incrementsFastMultiplierConstant g (4 * max P₀ P₁)
  let L := W*(Fintype.card J : ℝ)*adj*V
  let b := max L (R_B*(K₀*L+1))
  let tan := (2:ℝ)^N*GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M) N * b * 1
  let normal := (2:ℝ)^N*F₀*((2:ℝ)^N*E₀*tan)
  let gram := (2:ℝ)^N*G₀*GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  let CT := (2:ℝ)^N*gram*tan
  let fast := 2 * GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n) *
    GlobalEmbedding.Paper.incrementsFastMultiplierConstant N (4 * max P₀ P₁)
  let base := |fast*CT| + |fast*normal| + |modulated*Ct|
  refine ⟨base,by dsimp only [base]; positivity,?_⟩
  intro price hprice ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    Fstar e smooth he hΩe G μ H B frame strength hμ himm reserve hGj hH hs hshape hn row hrow hrowj
    hframe hstrength i₀ c hchart ξ mixed pencil det hframeval hright frameTable K compact hKΩ T input C carrier env pos
  obtain ⟨sr,si,support,table⟩ := input
  obtain ⟨packet⟩ := book ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    Fstar e smooth he hΩe μ H B T.1 T.2 frame strength hμ himm reserve hGj hH hs hshape hn hrow hrowj
    sr si hframe hstrength i₀ c hchart det hframeval hright
    (fun i hi z hz ↦ ⟨(table i hi z hz).1,(table i hi z hz).2,frameTable i hi z hz⟩)
    K compact hKΩ support
  have enlarge (x y z : ℝ) : x ≤ |x|+|y|+|z| := by
    linarith [le_abs_self x,abs_nonneg y,abs_nonneg z]
  have tanPaid : fast*CT ≤ price := (enlarge _ _ _).trans hprice
  have normPaid : fast*normal ≤ price := (le_abs_self _).trans (by
    dsimp only [base] at hprice
    linarith [abs_nonneg (fast*CT),abs_nonneg (modulated*Ct)])
  have errPaid : modulated*Ct ≤ price := (le_abs_self _).trans (by
    dsimp only [base] at hprice
    linarith [abs_nonneg (fast*CT),abs_nonneg (fast*normal)])
  have paid := integerUnit_raw_prices (μ := μ) hw hell hΔ tanPaid normPaid errPaid
  let right (y : Eu n) : StrongDual ℝ (Eu n) :=
    (1/2 : ℝ) • Function.invFun (mixed y) ((T.2 y).comp (B y).ker.subtypeL)
  let left (y : Eu n) : StrongDual ℝ (Eu n) :=
    (-1/2 : ℝ) • Function.invFun (mixed y) ((T.1 y).comp (B y).ker.subtypeL)
  let realField (y : Eu n) := freeGramRightInverse (fderiv ℝ G y) ((μ*w) • C.1 y) +
    frame y (strength y ((InnerProductSpace.toDual ℝ (Eu k)).symm
      (metricRowCoefficient (H y) (B y)
        (-mixedStressCovector j (ξ y) (left y) - (1/2 : ℝ) • T.1 y))))
  let imagField (y : Eu n) := freeGramRightInverse (fderiv ℝ G y) ((μ*w) • C.2 y) +
    frame y (strength y ((InnerProductSpace.toDual ℝ (Eu k)).symm
      (metricRowCoefficient (H y) (B y)
        (mixedStressCovector j (ξ y) (right y) - (1/2 : ℝ) • T.2 y))))
  have negative (v : StrongDual ℝ S) : (-1 : ℝ) • v = -v := by
    ext x
    change (-1 : ℝ) * v x = -(v x)
    ring
  have realRead : env.1 = realField := by
    funext y
    change integerCarrierEnvelopeAt j (ξ y) (H y) (B y) (frame y) (strength y) (fderiv ℝ G y)
      μ w (-1) (C.1 y) ((InnerProductSpace.toDual ℝ (Eu n)).symm (left y)) (T.1 y) = realField y
    unfold integerCarrierEnvelopeAt
    rw [LinearIsometryEquiv.apply_symm_apply, negative]
  have imagRead : env.2 = imagField := by
    funext y
    change integerCarrierEnvelopeAt j (ξ y) (H y) (B y) (frame y) (strength y) (fderiv ℝ G y)
      μ w 1 (C.2 y) ((InnerProductSpace.toDual ℝ (Eu n)).symm (right y)) (T.2 y) = imagField y
    unfold integerCarrierEnvelopeAt
    rw [LinearIsometryEquiv.apply_symm_apply, one_smul]
  have positions : pos = integerModulatedPositions carrier realField imagField :=
    congrArg₂ (integerModulatedPositions carrier) realRead imagRead
  refine ⟨?_⟩
  rw [positions]
  exact repricePlacedIntegerMode packet paid.1 paid.2.1 paid.2.2



/-- A finite menu may have its own grade and source-independent coefficient
bounds in each entry. The single resulting price precedes all the carriers,
physical widths and unit source fields. Empty menus are included. -/
theorem exists_integerUnitPlacement_finite_prices {«D» «ι» J S F Nₘ : Type*} {n k : ℕ} [Fintype «D»]
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ] [IsManifold 𝓘(ℝ,Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (grade : «D» → ℕ) (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : «D» → ℝ)
    (hP₀ : ∀ d, 0 ≤ P₀ d) (hP₁ : ∀ d, 0 ≤ P₁ d) (hR₀ : ∀ d, 0 ≤ R₀ d)
    (hV : ∀ d, 0 ≤ V d) (hR : ∀ d, 0 ≤ R_B d) (hF : ∀ d, 0 ≤ F₀ d) (hE : ∀ d, 0 ≤ E₀ d)
    (hcG : ∀ d, 0 < cG d) (hG₀ : ∀ d, 0 ≤ G₀ d) :
    ∃ price : ℝ, 0 ≤ price ∧ ∀ d, IntegerUnitPlacement («ι» := «ι») (Nₘ := Nₘ) (k := k) j β u
      (grade d) (P₀ d) (P₁ d) (R₀ d) (V d) (R_B d) (F₀ d) (E₀ d) (cG d) (G₀ d) price := by
  classical
  choose C positive place using fun d ↦ exists_integerUnitPlacement_price («ι» := «ι») (Nₘ := Nₘ) (k := k) j β u
    (grade d) (P₀ d) (P₁ d) (R₀ d) (V d) (R_B d) (F₀ d) (E₀ d) (cG d) (G₀ d)
    (hP₀ d) (hP₁ d) (hR₀ d) (hV d) (hR d) (hF d) (hE d) (hcG d) (hG₀ d)
  exact ⟨∑ d, C d, Finset.sum_nonneg (fun d _ ↦ positive d),fun d ↦
    place d _ (Finset.single_le_sum (fun d _ ↦ positive d) (Finset.mem_univ d))⟩

/-- At a normalized source, the actual sampled tensor floor pays the
Riesz row section. Its value is fixed by the row identification and floor
before either the shaped Hessian or the stress input is selected. -/
def IntegerRieszRowBudget {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {n k : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (α R : ℝ) : Prop :=
  ∀ (μ : ℝ) (G : Eu n → Eu (criticalDim n)) (B : Eu n → S →L[ℝ] Eu k)
    (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k) (x : Eu n),
    Function.Surjective (B x) →
    (∀ a b : Eu n, B x (j.symm (symmetricSquareProduct (Eu n) a b)) =
      μ⁻¹ • ((frame x).comp (strength x)).adjoint
        ((LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ G) x a b))) →
    (∀ v : Eu k, α * ‖v‖ ≤ ‖normalRowSynthesis μ G
      (fun (i : Fin k) y ↦ frame y (strength y (EuclideanSpace.single i 1))) x v‖) →
    ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B x)‖ ≤ R

theorem exists_integerRieszRowBudget {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {n k : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) {α : ℝ} (hα : 0 < α) :
    ∃ R : ℝ, 0 ≤ R ∧ IntegerRieszRowBudget (k := k) j α R := by
  obtain ⟨c,hc,shape⟩ := mixed_carrier_shape_row_conorm_transfer j
  refine ⟨(α/c)⁻¹,(inv_pos.mpr (div_pos hα hc)).le,?_⟩
  intro μ G B frame strength x surj identity floor
  apply mixed_carrier_riesz_row_inverse_norm_le (B x) surj (div_pos hα hc)
  intro v
  calc
    α/c*‖v‖ = (α*‖v‖)/c := by ring
    _ ≤ ‖(B x).adjoint v‖ := (div_le_iff₀ hc).mpr
      (((floor v).trans (shape (criticalDim n) k μ G frame strength B x identity v)).trans_eq (mul_comm _ _))

/-- The same genuine Riesz row cost pays for every grade of a word. This
version buys the common packet price directly from the positive tensor floor. -/
theorem exists_integerUnitPlacement_prices_of_shape_floor {«D» «ι» J S F Nₘ : Type*} {n k : ℕ} [Fintype «D»]
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ] [IsManifold 𝓘(ℝ,Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (grade : «D» → ℕ) (P₀ P₁ R₀ V F₀ E₀ cG G₀ : «D» → ℝ) {α : ℝ} (hα : 0 < α)
    (hP₀ : ∀ d, 0 ≤ P₀ d) (hP₁ : ∀ d, 0 ≤ P₁ d) (hR₀ : ∀ d, 0 ≤ R₀ d)
    (hV : ∀ d, 0 ≤ V d) (hF : ∀ d, 0 ≤ F₀ d) (hE : ∀ d, 0 ≤ E₀ d)
    (hcG : ∀ d, 0 < cG d) (hG₀ : ∀ d, 0 ≤ G₀ d) :
    ∃ R price : ℝ, 0 ≤ R ∧ IntegerRieszRowBudget (k := k) j α R ∧ 0 ≤ price ∧
      ∀ d, IntegerUnitPlacement («ι» := «ι») (Nₘ := Nₘ) (k := k) j β u (grade d) (P₀ d) (P₁ d)
        (R₀ d) (V d) R (F₀ d) (E₀ d) (cG d) (G₀ d) price := by
  obtain ⟨R,hR,actual⟩ := exists_integerRieszRowBudget (k := k) j hα
  obtain ⟨price,positive,place⟩ := exists_integerUnitPlacement_finite_prices («ι» := «ι») (Nₘ := Nₘ)
    (k := k) j β u grade P₀ P₁ R₀ V (fun _ ↦ R) F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV (fun _ ↦ hR) hF hE hcG hG₀
  exact ⟨R,price,hR,actual,positive,place⟩

open scoped ComplexConjugate in
/-- Reverse a placed Fourier character. Both quadratures use the original
reference metric, support and prices. -/
def conjugatePlacedIntegerMode {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold 𝓘(ℝ,Eu n) ∞ M] {G : M → Eu (criticalDim n)}
    (smooth : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ G)
    {e : OpenPartialHomeomorph M (Eu n)} (he : e ∈ maximalAtlas 𝓘(ℝ,Eu n) ∞ M)
    {Ω Z K : Set (Eu n)} (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) (inside : Ω ⊆ e.target)
    {μ w value velocity errorFee : ℝ} {g : ℕ}
    {carrier : Eu n → ℂ} {principal transport : Eu n → Eu n → Eu n → ℂ}
    {UR UI : Eu n → Eu (criticalDim n)}
    (Q : PlacedIntegerMode G e Ω Z K μ w g value velocity errorFee carrier principal transport UR UI) :
    PlacedIntegerMode G e Ω Z K μ w g value velocity errorFee (fun y ↦ conj (carrier y))
      (fun a b y ↦ conj (principal a b y)) (fun a b y ↦ conj (transport a b y)) UR (-UI) := by
  let flipped := scaledPlacedIntegerMode smooth he openΩ sample inside Q (-1)
  have field : flipped.mode.imagField = -Q.mode.imagField := by
    change (-1 : ℝ) • Q.mode.imagField = -Q.mode.imagField
    exact neg_one_smul ℝ _
  have placed := flipped.imagPlacement
  rw [field,neg_one_smul] at placed
  have regular := flipped.imagSmooth
  have support := flipped.imagSupport
  rw [field] at regular support
  have transportEq (a b : Eu n) :
      (fun y ↦ w * (conj (carrier y) * conj (transport a b y)).re) =
        fun y ↦ w * (carrier y * transport a b y).re := by
    funext y
    rw [← map_mul (starRingEnd ℂ) (carrier y) (transport a b y),Complex.conj_re]
  refine ⟨⟨Q.mode.realField,-Q.mode.imagField,Q.mode.realSmooth⟩,
    Q.realPlacement,placed,regular,Q.realSupport,support,?_,?_,?_,?_⟩
  · intro δ hδ z hz
    have paid := (flipped.sampled δ hδ z hz).2
    rw [field] at paid
    exact ⟨(Q.sampled δ hδ z hz).1,by simpa only [abs_neg,abs_one,one_mul] using paid⟩
  · intro a b
    rw [transportEq]
    exact Q.transportRegular a b
  · intro δ hδ a b i hi z hz
    rw [transportEq]
    exact Q.transportBound δ hδ a b i hi z hz
  · intro z hz a b
    obtain ⟨nonzero,identity⟩ := Q.metric z hz a b
    refine ⟨fun h ↦ nonzero (by simpa using congrArg (starRingEnd ℂ) h),?_⟩
    intro γ
    have sign : deriv (γ (-Q.mode.imagField)) (0 : ℝ) = -deriv (γ Q.mode.imagField) 0 := by
      simpa only [neg_one_smul,neg_one_mul] using
        quartic_path_deriv_source_smul G Q.mode.imagField smooth Q.imagSmooth (-1) e a b z
    change (conj (carrier z))⁻¹ * (Complex.ofReal (deriv (γ Q.mode.realField) (0 : ℝ)) +
      Complex.I * Complex.ofReal (deriv (γ (-Q.mode.imagField)) (0 : ℝ))) = _
    change (carrier z)⁻¹ * (Complex.ofReal (deriv (γ Q.mode.realField) (0 : ℝ)) +
      Complex.I * Complex.ofReal (deriv (γ Q.mode.imagField) (0 : ℝ))) = _ at identity
    rw [sign]
    simpa only [map_inv₀,map_mul,map_add,Complex.conj_ofReal,Complex.conj_I,
      Complex.ofReal_neg,neg_mul,mul_neg] using congrArg (starRingEnd ℂ) identity

/-- Scaling the prepriced unit pair puts its actual sampled/transport fees
in the common raw-price form used in the finite return ledger. The
principal and the two global placements come from the supplied unit pair. -/
def integerUnit_scaled_prices {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold 𝓘(ℝ,Eu n) ∞ M] {G : M → Eu (criticalDim n)}
    (smooth : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ G)
    {e : OpenPartialHomeomorph M (Eu n)} (he : e ∈ maximalAtlas 𝓘(ℝ,Eu n) ∞ M)
    {Ω Z K : Set (Eu n)} (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) (inside : Ω ⊆ e.target)
    {μ w ell Δ price : ℝ} {g : ℕ} {carrier : Eu n → ℂ} {principal transport : Eu n → Eu n → Eu n → ℂ}
    {UR UI : Eu n → Eu (criticalDim n)}
    (Q : PlacedIntegerMode G e Ω Z K μ w g (integerReturnRawValue μ w Δ 1 price price 1)
      (integerReturnRawVelocity μ w Δ 1 price price 1) (integerReturnRawError w ell Δ 1 price 1)
      carrier principal transport UR UI) (r : ℝ) :
    PlacedIntegerMode G e Ω Z K μ w g (integerReturnRawValue μ w Δ 1 price price |r|)
      (integerReturnRawVelocity μ w Δ 1 price price |r|) (integerReturnRawError w ell Δ 1 price |r|)
      carrier (fun a b y ↦ (r:ℂ)*principal a b y) (fun a b y ↦ (r:ℂ)*transport a b y)
      (r • UR) (r • UI) := by
  let scaled := scaledPlacedIntegerMode smooth he openΩ sample inside Q r
  apply repricePlacedIntegerMode scaled
  · unfold integerReturnRawValue; apply le_of_eq; ring
  · unfold integerReturnRawVelocity; apply le_of_eq; ring
  · unfold integerReturnRawError; apply le_of_eq; ring

set_option maxHeartbeats 1200000 in
/-- Pass from the prepriced unit solve to a solve on any positive source
majorant. Its principal, slow transport and both global positions belong
to the actual recursively supplied source. -/
theorem integerUnitPlacement_restore {«ι» J S F Nₘ : Type*} {n k : ℕ}
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ] [IsManifold 𝓘(ℝ,Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)} {β : Module.Basis J ℝ (StrongDual ℝ (Eu n))} {u : Module.Basis J ℝ F}
    {g : ℕ} {P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ price sz : ℝ}
    (unit : IntegerUnitPlacement («ι» := «ι») (Nₘ := Nₘ) (k := k) j β u g P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ price)
    (positive : 0 < sz) :
    IntegerPricedPlacement («ι» := «ι») (Nₘ := Nₘ) (k := k) j β u g P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ price sz := by
  classical
  intro ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁ Fstar e smooth
    he hΩe G μ H B frame strength hμ himm reserve hGj hH hs hshape hn row hrow hrowj hframe hstrength
    i₀ c hchart ξ mixed pencil det hframeval hright frameTable K compact hKΩ T input C carrier env pos
  have normalized := input.normalize openΩ sample positive
  obtain ⟨unitPacket⟩ := unit ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    Fstar e smooth he hΩe μ H B frame strength hμ himm reserve hGj hH hs hshape hn hrow hrowj hframe
    hstrength i₀ c hchart det hframeval hright frameTable K compact hKΩ (sz⁻¹ • T) normalized
  have invert (z : Eu n) (hz : z ∈ Ω) : Function.Bijective (mixed z) := by
    apply integerFeedback_bijective_of_reading β u (c.fiberEquiv z (hchart hz)) (mixed z)
    have same : (fun i l ↦ mixed z (β l) (c.fiberEquiv z (hchart hz) (u i)) : Matrix J J ℝ) =
        fun i l ↦ pencil z (β l) (c.inclusion z (u i)) := by
      funext i l
      change mixedStressCovector j (ξ z) (β l) (c.fiberEquiv z (hchart hz) (u i) : S) =
        mixedStressCovector j (ξ z) (β l) (c.inclusion z (u i))
      rw [c.inclusion_eq z (hchart hz) (u i)]
    rw [same]
    exact abs_pos.mp (hΔ.trans_le (det z hz))
  let restored := restoredIntegerUnitPacket j ξ H B frame strength Fstar smooth e he openΩ sample hΩe invert
    μ w g _ _ _ carrier T positive unitPacket
  refine ⟨repricePlacedIntegerMode restored ?_ ?_ ?_⟩
  · unfold integerReturnRawValue; apply le_of_eq; ring
  · unfold integerReturnRawVelocity; apply le_of_eq; ring
  · unfold integerReturnRawError; apply le_of_eq; ring

set_option maxHeartbeats 1600000 in
/-- A complete nonzero integer word over its fixed support. The original
raw geometric data and the two initial source fields produce one placed
finite sum. Every intermediate principal cancels before the final price
is taken; only the last transport is charged in its scalar remainder. -/
theorem exists_combinedIntegerWord_of_geometry {«ι» J S F Nₘ : Type*} {n k : ℕ}
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ] [IsManifold 𝓘(ℝ,Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (grade depth : ℕ) (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ κ price : ℝ, 1 ≤ κ ∧ 0 ≤ price ∧
    let N := grade+3+depth
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : «ι» →₀ ℤ) (φ : «ι» → Eu n → ℝ) (wavelength : «ι» → ℝ) (w : ℝ),
    0 < w → w ≤ 1 → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell^i * ‖iteratedFDeriv ℝ (i+1) (φ l) x‖ ≤ P₁*Δ) →
    ∀ (Fstar : Nₘ → Eu (criticalDim n)) (e : OpenPartialHomeomorph Nₘ (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ Fstar →
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ Nₘ → Ω ⊆ e.target →
    let G := Fstar ∘ (e.symm : Eu n → Nₘ)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k)
      (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k),
    μ ≠ 0 → (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell^i * ‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    (∀ y ∈ Ω, ∀ q : Eu k, frame y (strength y q) ∈
      (LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell^d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell^i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell^i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    ∀ K : Set (Eu n), IsCompact K → K ⊆ Ω →
    ∀ T : (Eu n → StrongDual ℝ S) × (Eu n → StrongDual ℝ S), ∀ u₀ : ℝ, 0 < u₀ →
    IntegerReturnInput Ω Z K ell N u₀ T →
    let gain := κ*(w/(ell*Δ))
    let sz := fun a : Fin (depth+1) ↦ gain^a.val*u₀
    let rows := integerReturnRows j w G B mixed T
    let C := fun a : Fin (depth+1) ↦ integerReturnCovectors B mixed (rows a.val)
    let carrier := fun y : Eu n ↦ ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let position := fun a : Fin (depth+1) ↦
      let pq := integerCarrierEnvelopes j ξ H B frame strength G μ w (rows a.val)
      integerModulatedPositions carrier pq.1 pq.2
    let velocity := fun a : Fin (depth+1) ↦ integerReturnRawVelocity μ w Δ 1 price price (sz a)
    let last := Fin.last depth
    Nonempty (PlacedIntegerMode Fstar e Ω Z K μ w (grade+2) (∑ a, velocity a) (∑ a, velocity a)
      (integerReturnRawError w ell Δ price κ (sz last)) carrier (integerReturnPrincipal j T)
      (integerPacketLC Fstar e (C last).1 (C last).2)
      (∑ a, (position a).1) (∑ a, (position a).2)) := by
  classical
  obtain ⟨κ,hκ,payRows⟩ := exists_integerReturn_geometry_budget («ι» := «ι») (k := k) j β u grade depth
    P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  let g := integerReturnGrade grade depth
  obtain ⟨price,hprice,units⟩ := exists_integerUnitPlacement_finite_prices («ι» := «ι») (Nₘ := Nₘ) (k := k)
    j β u g (fun _ ↦ P₀) (fun _ ↦ P₁) (fun _ ↦ R₀) (fun _ ↦ V) (fun _ ↦ R_B)
    (fun _ ↦ F₀) (fun _ ↦ E₀) (fun _ ↦ cG) (fun _ ↦ G₀) (fun _ ↦ hP₀) (fun _ ↦ hP₁)
    (fun _ ↦ hR₀) (fun _ ↦ hV) (fun _ ↦ hR) (fun _ ↦ hF) (fun _ ↦ hE) (fun _ ↦ hcG) (fun _ ↦ hG₀)
  refine ⟨κ,price,hκ,hprice,?_⟩
  intro N ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hw₁ hwℓ hfast hm hφ hφ₀ hφ₁ Fstar e hFstar
    he hΩe G μ H B frame strength hμ himm reserve hGj hH hs hshape hn row hrow hrowj hframe hstrength i₀ c hchart
    ξ mixed pencil det hframeval hright frameTable K compact hKΩ T u₀ hu₀ initial gain sz rows C carrier position vel last
  have regG : ContDiffOn ℝ ∞ G e.target := (hFstar.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have regΩ := regG.mono hΩe
  have source := payRows ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hwℓ hfast hm hφ hφ₀ hφ₁
    G μ H B frame strength regΩ himm reserve hGj hH hs hshape hrow hrowj hframe hstrength i₀ c hchart
    det hframeval hright frameTable K compact.isClosed T u₀ hu₀ initial
  have positive (a : Fin (depth+1)) : 0 < sz a :=
    mul_pos (pow_pos (mul_pos (zero_lt_one.trans_le hκ) (div_pos hw (mul_pos hell hΔ))) _) hu₀
  let val := fun a ↦ integerReturnRawValue μ w Δ 1 price price (sz a)
  let err := fun a ↦ integerReturnRawError w ell Δ 1 price (sz a)
  have stage (a : Fin (depth+1)) : Nonempty (PlacedIntegerMode Fstar e Ω Z K μ w (g a) (val a) (vel a)
      (err a) carrier (integerReturnPrincipal j (rows a.val))
      (integerPacketLC Fstar e (C a).1 (C a).2) (position a).1 (position a).2) := by
    have lower : (g a)+1 ≤ N := by dsimp [g,integerReturnGrade,N]; omega
    have gEq : (g a)+1 = grade+3+(depth-a.val) := by dsimp [g,integerReturnGrade]; omega
    have incoming : IntegerReturnInput Ω Z K ell ((g a)+1) (sz a) (rows a.val) := by
      rw [gEq]; exact source a.val (Nat.le_of_lt_succ a.isLt)
    exact integerUnitPlacement_restore (units a) (positive a) ell Δ hell hΔ hΔ₁ Ω Z openΩ sample
      m φ wavelength w hw hwℓ hfast hm hφ hφ₀ (fun i hi h ↦ hφ₁ i hi (h.trans lower))
      Fstar e hFstar he hΩe μ H B frame strength hμ himm reserve (fun i hi ↦ hGj i (hi.trans lower))
      hH hs hshape hn hrow (fun i hp hi ↦ hrowj i hp (hi.trans lower)) hframe hstrength i₀ c hchart
      det hframeval hright (fun i hi ↦ frameTable i (hi.trans lower)) K compact hKΩ (rows a.val) incoming
  have valVel (a : Fin (depth+1)) : val a ≤ vel a := by
    dsimp only [val,vel,integerReturnRawValue,integerReturnRawVelocity]
    apply div_le_div_of_nonneg_left _ (mul_pos hw hΔ) (mul_le_of_le_one_left hΔ.le hw₁)
    have hsz := (positive a).le
    positivity
  have velNonneg (a : Fin (depth+1)) : 0 ≤ vel a := by
    have hsz := (positive a).le
    dsimp only [vel,integerReturnRawVelocity]
    positivity
  have body := (compact.image_of_continuousOn (e.symm.continuousOn.mono (hKΩ.trans hΩe))).isClosed
  let packet := combinedPlacedIntegerReturn Fstar hFstar e he Ω Z K body (sample.trans hΩe) μ w hw carrier
    (fun a ↦ integerReturnPrincipal j (rows a.val)) (fun a ↦ (C a).1) (fun a ↦ (C a).2)
    (fun a ↦ (position a).1) (fun a ↦ (position a).2) val vel err valVel velNonneg
    (fun a ↦ (stage a).some) (fun a y hy b d ↦ integerReturnRows_cancellation
      Fstar e j w B mixed T (regΩ.contDiffAt (openΩ.mem_nhds hy)) a.val b d)
  have tail : err last ≤ integerReturnRawError w ell Δ price κ (sz last) := by
    have hsz := (positive last).le
    have enlarge := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hκ (mul_nonneg hprice hw.le)) hsz
    unfold err integerReturnRawError
    apply div_le_div_of_nonneg_right _ (mul_nonneg hell.le hΔ.le)
    calc
      _ = price*w*1*sz last := by ring
      _ ≤ price*w*κ*sz last := enlarge
      _ = _ := by ring
  exact ⟨repricePlacedIntegerMode packet le_rfl le_rfl tail⟩

#print axioms nativePacketBounds_of_trig_envelopes
#print axioms exists_integerUnitPlacement_finite_prices
#print axioms exists_integerUnitPlacement_prices_of_shape_floor
#print axioms conjugatePlacedIntegerMode
#print axioms integerUnitPlacement_restore
#print axioms exists_combinedIntegerWord_of_geometry

end CriticalEmbedding.Convergence
end
