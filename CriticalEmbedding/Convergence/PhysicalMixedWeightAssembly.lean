import CriticalEmbedding.Convergence.PhysicalIntegerUnitPrices
import CriticalEmbedding.Convergence.PhysicalReturnWords
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-! Mixed weights of the physical quartic. Each placed word uses the original
two scalar stress rows on its solving chart. Its charged body is the closure
of their joint nonzero set inside that chart. Thus an unused region of a
cutoff cannot create an additional word in the physical sum. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1

section Body
variable {X S : Type*} [TopologicalSpace X] [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The smallest closed body required by the two actual incoming rows. -/
def mixedWordBody (Ω : Set X) (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) : Set X :=
  closure {y | y ∈ Ω ∧ (T.1 y ≠ 0 ∨ T.2 y ≠ 0)}

theorem mixedWordBody_subset {Ω K : Set X} (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    (closed : IsClosed K) (out : ∀ y ∈ Ω, y ∉ K → T.1 y = 0 ∧ T.2 y = 0) : mixedWordBody Ω T ⊆ K := by
  apply closure_minimal _ closed
  intro y hy
  by_contra outside
  exact hy.2.elim (fun bad ↦ bad (out y hy.1 outside).1) (fun bad ↦ bad (out y hy.1 outside).2)

theorem mixedWordBody_exterior {Ω : Set X} (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    {y : X} (hy : y ∈ Ω) (out : y ∉ mixedWordBody Ω T) : T.1 y = 0 ∧ T.2 y = 0 := by
  constructor
  · by_contra bad
    exact out (subset_closure ⟨hy,Or.inl bad⟩)
  · by_contra bad
    exact out (subset_closure ⟨hy,Or.inr bad⟩)

end Body

section LocalCount
variable {κ «ι» M : Type*} [DecidableEq κ] {n N : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
variable [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Row" => κ →₀ ℤ

/-- A nonzero mixed source in any neighborhood of the observation point
is enough to count its word. All tangent tests use the same primary set,
so there is no cardinality factor for the tangent tests. -/
theorem mixedWord_mem_of_local_forcing {A B C : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row) (kc : LiftedWeightCarriers pc Row)
    (P : Finset κ) (e : OpenPartialHomeomorph M X) (i : Fin 3) {O : Set X}
    (primary : ∀ z ∈ O, ∀ d, IntegerVelocityWordsAt ka P 1 e z d)
    (second : 1 ≤ i.val → ∀ z ∈ O, ∀ d, IntegerVelocityWordsAt kb P 2 e z d)
    (third : 2 ≤ i.val → ∀ z ∈ O, ∀ d, IntegerVelocityWordsAt kc P 3 e z d)
    (word : Row) (active : ∃ w ∈ O, ∃ a b : X,
      let f := integerQuarticForcingTable ka kb kc e a b w i
      f.1 word+f.1 (-word) ≠ 0 ∨ f.2 word-f.2 (-word) ≠ 0) :
    word ∈ integerPrimaryWords P (i.val+2) := by
  obtain ⟨w,hw,a,b,seen⟩ := active
  let f := integerQuarticForcingTable ka kb kc e a b w i
  have table : IntegerTableOn P (i.val+2) f := by
    fin_cases i
    · exact (physicalGram_integerTableOn ka ka P 1 1 e w a b (primary w hw a) (primary w hw b)).neg
    · exact ((physicalGram_integerTableOn ka kb P 1 2 e w a b (primary w hw a) (second (by decide) w hw b)).add
        (physicalGram_integerTableOn kb ka P 2 1 e w a b (second (by decide) w hw a) (primary w hw b))).neg
    · exact (quartic_physical_integer_word_tables ka kb kc P e w a b
        (primary w hw) (second (by decide) w hw) (third (by decide) w hw)).2.2
  by_contra out
  have other : -word ∉ integerPrimaryWords P (i.val+2) :=
    fun h ↦ out (by simpa only [neg_neg] using integerPrimaryWords_neg h)
  obtain ⟨c₁,s₁⟩ := table word out
  obtain ⟨c₂,s₂⟩ := table (-word) other
  change f.1 word+f.1 (-word) ≠ 0 ∨ f.2 word-f.2 (-word) ≠ 0 at seen
  simp [c₁,c₂,s₁,s₂] at seen

/-- Chart membership in the true body gives an actual nonzero incoming
row on the overlap with every open observation neighborhood. -/
theorem mixedWordBody_overlap {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (e d : OpenPartialHomeomorph M X) {Ω O : Set X} (openO : IsOpen O) {z : X}
    (hz : z ∈ d.target) (center : z ∈ O) (inside : Ω ⊆ e.target)
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    (bodyIn : mixedWordBody Ω T ⊆ e.target) (charged : d.symm z ∈ e.symm '' mixedWordBody Ω T) :
    ∃ y ∈ Ω, e.symm y ∈ d.source ∧ d (e.symm y) ∈ O ∧ (T.1 y ≠ 0 ∨ T.2 y ≠ 0) := by
  obtain ⟨x,hx,same⟩ := charged
  have target := bodyIn hx
  have inD : e.symm x ∈ d.source := by rw [same]; exact d.map_target hz
  have reg := (d.continuousAt inD).comp (e.continuousAt_symm target)
  have atO : d (e.symm x) ∈ O := by rw [same,d.right_inv hz]; exact center
  have near : {y : X | e.symm y ∈ d.source ∧ d (e.symm y) ∈ O} ∈ 𝓝 x :=
    Filter.inter_mem ((e.continuousAt_symm target) (d.open_source.mem_nhds inD)) (reg (openO.mem_nhds atO))
  obtain ⟨y,hy₁,hy₂⟩ := (mem_closure_iff_nhds.mp hx) _ near
  exact ⟨y,hy₂.1,hy₁.1,hy₁.2,hy₂.2⟩

/-- A label may be repeated on separate raw localization pieces. Count
the occupied piece identifiers along with the integer character, using
injectivity only within the active family. -/
theorem mixedWord_active_count {«D» J : Type*} [DecidableEq «D»] [DecidableEq J]
    (I : Finset J) (pieces : Finset «D») (cut : J → «D») (label : J → Row) (P : Finset κ) (degree : ℕ)
    (activeCut : ∀ j ∈ I, cut j ∈ pieces) (activeWord : ∀ j ∈ I, label j ∈ integerPrimaryWords P degree)
    (unique : Set.InjOn (fun j ↦ (cut j,label j)) (I : Set J)) :
    I.card ≤ pieces.card*(integerPrimaryWords P degree).card := by
  calc
    I.card = (I.image (fun j ↦ (cut j,label j))).card := (Finset.card_image_of_injOn unique).symm
    _ ≤ (pieces ×ˢ integerPrimaryWords P degree).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨activeCut j hj,activeWord j hj⟩
    _ = _ := Finset.card_product _ _

/-- Pay the original amplitude of every word currently charged in a
chart. The loss counts both the primary letters and any distinct
localization pieces carrying the same word. -/
theorem mixedWord_active_source_price {«D» J : Type*} [DecidableEq «D»] [DecidableEq J]
    (I : Finset J) (pieces : Finset «D») (cut : J → «D») (label : J → Row) (P : Finset κ) (degree r : ℕ)
    (seed : J → ℝ) {h v A B C p t loss : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hv : 0 < v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (many : (P.card:ℝ) ≤ A*h^(-p)) (cuts : (pieces.card:ℝ) ≤ C*h^(-t))
    (activeCut : ∀ j ∈ I, cut j ∈ pieces) (activeWord : ∀ j ∈ I, label j ∈ integerPrimaryWords P degree)
    (unique : Set.InjOn (fun j ↦ (cut j,label j)) (I : Set J))
    (source : ∀ j ∈ I, seed j ≤ B*h^(-loss)*v^(-3*(r:ℝ)/2)) :
    (∑ j ∈ I, seed j) ≤ (C*(1+2*A)^degree*B)*h^(-(t+(degree:ℝ)*p+loss))*v^(-3*(r:ℝ)/2) := by
  have count : (I.card:ℝ) ≤ C*(1+2*A)^degree*h^(-(t+(degree:ℝ)*p)) := by
    have crude : (I.card:ℝ) ≤ (pieces.card:ℝ)*((integerPrimaryWords P degree).card:ℝ) := by
      exact_mod_cast mixedWord_active_count I pieces cut label P degree activeCut activeWord unique
    apply (crude.trans (mul_le_mul cuts (integerWords_count_of_overlap P degree hh h₁ hA hp many)
      (Nat.cast_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hh.le _)))).trans_eq
    rw [show -(t+(degree:ℝ)*p) = -t + -((degree:ℝ)*p) by ring,Real.rpow_add hh]
    ring
  exact integerReturn_active_forcing I seed hh hv hB r count source

end LocalCount

section LocalizedIntegerWords
variable {κ «ι» J S F M : Type*} {n q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)

/-- The unpriced data of one localized nonzero forcing character. The
fields in the two slots are its original stress sources. -/
structure MixedIntegerWord (κ «ι» S F : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] (n q : ℕ) where
  source : «ι»
  label : κ →₀ ℤ
  phase : κ → E n → ℝ
  wavelength : κ → ℝ
  exponent : ℝ
  determinant : ℝ
  seed : ℝ
  domain : Set (E n)
  samples : Set (E n)
  outerBody : Set (E n)
  H : E n → S ≃L[ℝ] StrongDual ℝ S
  B : E n → S →L[ℝ] E q
  frame : E n → E q →L[ℝ] E (criticalDim n)
  strength : E n → E q →L[ℝ] E q
  center : E n
  kernel : KernelAtlasChart B F center
  forcing : (E n → StrongDual ℝ S) × (E n → StrongDual ℝ S)

local notation "Word" => MixedIntegerWord κ «ι» S F n q
variable [Fintype J] [DecidableEq J]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

def MixedIntegerWord.xi («D» : Word) (w : ℝ) (y : X) : StrongDual ℝ X :=
  ∑ l ∈ «D».label.support, ((«D».label l : ℝ)*(w/«D».wavelength l)) • fderiv ℝ («D».phase l) y

def MixedIntegerWord.carrier («D» : Word) (y : X) : ℂ :=
  ∏ l ∈ «D».label.support, Complex.exp (Complex.I*((«D».phase l y / «D».wavelength l : ℝ) : ℂ)) ^ («D».label l)

def MixedIntegerWord.body («D» : Word) := mixedWordBody «D».domain «D».forcing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev mixedWordDualSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)

attribute [local instance 2300] mixedWordDualSeminorm

private abbrev mixedWordFormSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

attribute [local instance 2300] mixedWordFormSeminorm

/-- All raw inputs in the window that are read by the mixed inverse. The
source norm is the full dual norm on its actual sampling set. -/
structure MixedIntegerWord.Raw («D» : Word) (e : OpenPartialHomeomorph M X) (Fᵣ : M → Y)
    (μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ) (N : ℕ) : Prop where
  determinant_le_one : «D».determinant ≤ 1
  openDomain : IsOpen «D».domain
  sample : «D».samples ⊆ «D».domain
  inChart : «D».domain ⊆ e.target
  compact : IsCompact «D».outerBody
  sampledBody : «D».outerBody ⊆ «D».samples
  seed_pos : 0 < «D».seed
  fastest : ∀ l ∈ «D».label.support, h^«D».exponent ≤ «D».wavelength l
  mass : (∑ l ∈ «D».label.support, |(«D».label l : ℝ)|) ≤ 4
  phaseSmooth : ∀ l ∈ «D».label.support, ContDiffOn ℝ ∞ («D».phase l) «D».domain
  phaseValue : ∀ y ∈ «D».samples, ∀ l ∈ «D».label.support, ‖fderiv ℝ («D».phase l) y‖ ≤ P₀
  phaseJet : ∀ i, 1 ≤ i → i ≤ N → ∀ y ∈ «D».samples, ∀ l ∈ «D».label.support,
    (Real.sqrt (h^«D».exponent))^i*‖iteratedFDeriv ℝ (i+1) («D».phase l) y‖ ≤ P₁*«D».determinant
  immersion : ∀ y ∈ «D».domain, Function.Injective (fderiv ℝ (Fᵣ ∘ (e.symm : X → M)) y)
  reserve : ∀ y ∈ «D».samples, ∀ a : X, cG*‖a‖^2 ≤ ‖fderiv ℝ (Fᵣ ∘ (e.symm : X → M)) y a‖^2
  position : ∀ i ≤ N, ∀ y ∈ «D».samples, (Real.sqrt (h^«D».exponent))^i *
    ‖iteratedFDeriv ℝ (i+1) (Fᵣ ∘ (e.symm : X → M)) y‖ ≤ G₀
  positive : ∀ y ∈ «D».domain, ∀ v : S, v ≠ 0 → 0 < «D».H y v v
  surj : ∀ y ∈ «D».domain, Function.Surjective («D».B y)
  shape : ∀ y ∈ «D».domain, ∀ a b : X, «D».B y (j.symm (symmetricSquareProduct X a b)) =
    let G := Fᵣ ∘ (e.symm : X → M)
    μ⁻¹ • ((«D».frame y).comp («D».strength y)).adjoint
      ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ G) y a b))
  normal : ∀ y ∈ «D».domain, ∀ a, «D».frame y («D».strength y a) ∈
    (LinearMap.range (fderiv ℝ (Fᵣ ∘ (e.symm : X → M)) y).toLinearMap)ᗮ
  rowSmooth : ∀ i : Fin q, ContDiffOn ℝ ∞ (NewBatch09.normalizedNormalShapeRow μ (Fᵣ ∘ (e.symm : X → M))
    (fun y ↦ «D».frame y («D».strength y (EuclideanSpace.single i 1)))) «D».domain
  rowJet : ∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ «D».samples, (∑ i : Fin q, (Real.sqrt (h^«D».exponent))^d *
    ‖iteratedFDeriv ℝ d (NewBatch09.normalizedNormalShapeRow μ (Fᵣ ∘ (e.symm : X → M))
      (fun y ↦ «D».frame y («D».strength y (EuclideanSpace.single i (1 : ℝ))))) x‖) ≤ R₀*«D».determinant
  frameSmooth : ContDiffOn ℝ ∞ «D».frame «D».domain
  strengthSmooth : ContDiffOn ℝ ∞ «D».strength «D».domain
  inKernel : «D».domain ⊆ «D».kernel.domain
  det : ∀ y ∈ «D».domain, «D».determinant ≤ |Matrix.det (fun i l ↦
    coordinatePencilOperator j («D».xi (h^«D».exponent) y) (ContinuousLinearMap.id ℝ S)
      (β l) («D».kernel.inclusion y (basis i)))|
  kernelValue : ∀ x ∈ «D».samples, ∀ i, ‖«D».kernel.inclusion x (basis i)‖ ≤ V
  inverseValue : ∀ x ∈ «D».samples, ‖metricRowRightInverse («D».H x) («D».B x)‖ ≤ R_B
  frameJet : ∀ i ≤ N, ∀ x ∈ «D».samples, (Real.sqrt (h^«D».exponent))^i*‖iteratedFDeriv ℝ i «D».frame x‖ ≤ F₀ ∧
    (Real.sqrt (h^«D».exponent))^i*‖iteratedFDeriv ℝ i «D».strength x‖ ≤ E₀
  input : IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (h^«D».exponent)) N «D».seed «D».forcing

/-- Fees of the actual whole word given by the finite mixed inverse. The
two native position fees coincide after its finitely many velocities are
summed. The scalar fee contains just one outgoing transport. -/
def MixedIntegerWord.velocity («D» : Word) (L : ℕ) (μ h C K : ℝ) : ℝ :=
  let w := h^«D».exponent
  ∑ l : Fin (L+1), integerReturnRawVelocity μ w «D».determinant 1 K K
    ((C*(w/(Real.sqrt w*«D».determinant)))^l.val*«D».seed)

def MixedIntegerWord.error («D» : Word) (L : ℕ) (h C K : ℝ) : ℝ :=
  let w := h^«D».exponent
  integerReturnRawError w (Real.sqrt w) «D».determinant K C ((C*(w/(Real.sqrt w*«D».determinant)))^L*«D».seed)

def MixedIntegerWord.geometry (j : S ≃ₗ[ℝ] SymmetricSquare X) («D» : Word) (e : OpenPartialHomeomorph M X) (G : M → Y) (μ h : ℝ) :
    IntegerWordGeometry S n q :=
  ⟨j,«D».xi (h^«D».exponent),«D».H,«D».B,«D».frame,«D».strength,G ∘ (e.symm : X → M),μ,h^«D».exponent⟩

def MixedIntegerWord.sourcePlaced (j : S ≃ₗ[ℝ] SymmetricSquare X) («D» : Word) (e : OpenPartialHomeomorph M X) (G : M → Y)
    (m L : ℕ) (μ h C K : ℝ) : Prop :=
  let w := h^«D».exponent
  let geo : IntegerWordGeometry S n q := «D».geometry j e G μ h
  let last := integerReturnCovectors «D».B geo.mixed (geo.rows «D».forcing L)
  let loc := geo.positions «D».forcing «D».carrier
  Nonempty (PlacedIntegerMode G e «D».domain «D».samples «D».body μ w (m+2)
    («D».velocity L μ h C K) («D».velocity L μ h C K) («D».error L h C K) «D».carrier
    (integerReturnPrincipal j «D».forcing) (integerPacketLC G e last.1 last.2)
    (∑ d : Fin (L+1), (loc d.val).1) (∑ d : Fin (L+1), (loc d.val).2))

/-- The constants precede the family of labels and the rate h. A larger
compact enclosure only proves compactness of the true body. The global
mode itself is constructed on that smaller actual source support. -/
theorem exists_mixedWord_supplier [T2Space M] (m L : ℕ) (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ ∀ («D» : Word) (e : OpenPartialHomeomorph M X)
      (he : e ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M) (G : M → Y) (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ G)
      (μ h : ℝ), μ ≠ 0 → 0 < h → 0 < «D».determinant → h^«D».exponent ≤ 1 →
      «D».Raw j β basis e G μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ (m+3+L) → «D».sourcePlaced j e G m L μ h C K := by
  obtain ⟨C,K,hC,hK,buy⟩ := exists_combinedIntegerWord_of_geometry («ι» := κ) (Nₘ := M) (k := q)
    j β basis m L P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  refine ⟨C,K,hC,hK,?_⟩
  intro «D» e he G smooth μ h hμ hh hd w1 raw
  have bodySub := mixedWordBody_subset «D».forcing raw.compact.isClosed raw.input.2.2.1
  have comp : IsCompact «D».body := raw.compact.of_isClosed_subset isClosed_closure bodySub
  have inside := bodySub.trans (raw.sampledBody.trans raw.sample)
  have hnew : IntegerReturnInput «D».domain «D».samples «D».body (Real.sqrt (h^«D».exponent)) (m+3+L) «D».seed «D».forcing :=
    ⟨raw.input.1,raw.input.2.1,fun y hy out ↦ mixedWordBody_exterior «D».forcing hy out,raw.input.2.2.2⟩
  have hw := Real.rpow_pos_of_pos hh «D».exponent
  have small : h^«D».exponent ≤ Real.sqrt (h^«D».exponent) := by
    have sq := Real.sq_sqrt hw.le
    nlinarith [Real.sqrt_nonneg (h^«D».exponent),mul_nonneg hw.le (sub_nonneg.mpr w1)]
  have packet := buy (Real.sqrt (h^«D».exponent)) «D».determinant (Real.sqrt_pos.2 hw) hd raw.determinant_le_one
    «D».domain «D».samples raw.openDomain raw.sample «D».label «D».phase «D».wavelength (h^«D».exponent)
    hw w1 small raw.fastest raw.mass raw.phaseSmooth raw.phaseValue raw.phaseJet G e smooth he raw.inChart μ
    «D».H «D».B «D».frame «D».strength hμ raw.immersion raw.reserve raw.position raw.positive raw.surj raw.shape raw.normal
    raw.rowSmooth raw.rowJet raw.frameSmooth raw.strengthSmooth «D».center «D».kernel raw.inKernel raw.det
    raw.kernelValue raw.inverseValue raw.frameJet «D».body comp inside «D».forcing «D».seed raw.seed_pos hnew
  exact packet

end LocalizedIntegerWords
section Pricing
variable {κ «ι» J S F M : Type*} {n q N : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- Read the folded coefficient of the *actual* nonlinear forcing from
the first duals. The split chart contributes its actual spatial mask. -/
theorem MixedIntegerWord.body_character («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (e d : OpenPartialHomeomorph M X) (inside : «D».domain ⊆ e.target) (bodyIn : «D».body ⊆ e.target)
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ)) (i : Fin 3) (P : Finset κ) {O : Set X} (openO : IsOpen O)
    {z : X} (zO : z ∈ O) (zd : z ∈ d.target) (charged : d.symm z ∈ e.symm '' «D».body)
    (letters₁ : ∀ y ∈ O, ∀ a, IntegerVelocityWordsAt ka P 1 d y a)
    (letters₂ : 1 ≤ i.val → ∀ y ∈ O, ∀ a, IntegerVelocityWordsAt kb P 2 d y a)
    (letters₃ : 2 ≤ i.val → ∀ y ∈ O, ∀ a, IntegerVelocityWordsAt kc P 3 d y a)
    (mask : X → ℝ)
    (read : ∀ y ∈ «D».domain, e.symm y ∈ d.source → d (e.symm y) ∈ O → ∀ a b : X,
      let R := (d : M → X) ∘ (e.symm : X → M)
      let f := fun u v ↦ foldedIntegerSource (integerQuarticForcingTable ka kb kc d
        (fderiv ℝ R y u) (fderiv ℝ R y v) (R y) i) «D».label
      integerReturnPrincipal j «D».forcing a b y = (mask y : ℂ)*(f a b+f b a)/2) :
    «D».label ∈ integerPrimaryWords P (i.val+2) := by
  classical
  obtain ⟨y,hy,hd,ho,nz⟩ := mixedWordBody_overlap e d openO zd zO inside «D».forcing bodyIn charged
  have someSlot : ∃ a b, integerReturnPrincipal j «D».forcing a b y ≠ 0 := by
    by_contra! none
    have miss := integerReturnPrincipal_zero_at j «D».forcing y none
    exact nz.elim (fun bad ↦ bad miss.1) (fun bad ↦ bad miss.2)
  obtain ⟨a,b,nonzero⟩ := someSlot
  rw [read y hy hd ho a b] at nonzero
  apply mixedWord_mem_of_local_forcing ka kb kc P d i letters₁ letters₂ letters₃ «D».label
  refine ⟨d (e.symm y),ho,?_⟩
  by_contra none
  have vanish (u v : X) : foldedIntegerSource (integerQuarticForcingTable ka kb kc d u v (d (e.symm y)) i) «D».label = 0 := by
    by_contra nonzeroSlot
    exact none ⟨u,v,(foldedIntegerSource_ne_zero_iff _ _).1 nonzeroSlot⟩
  exact nonzero (by simp only [Function.comp_apply,vanish,add_zero,mul_zero,zero_div])

/-- A whole word is charged once on each side of the exact component
ledger. Its accumulated velocity sums the actual finite responses, and
its outgoing scalar uses only the final slow transport. -/
theorem MixedIntegerWord.charges («D» : Word) (L : ℕ) {μ h v C K c g : ℝ}
    (hh : 0 < h) (hv : 0 < v) (hC : 1 ≤ C) (hK : 0 ≤ K) (hc : 0 ≤ c) (hseed : 0 ≤ «D».seed)
    (vw : v ≤ h^«D».exponent) (w1 : h^«D».exponent ≤ 1) (hd : 0 < «D».determinant)
    (det : v^(1/2:ℝ) ≤ c*«D».determinant)
    (slow : h^«D».exponent/(Real.sqrt (h^«D».exponent)*«D».determinant) ≤ c*h^g)
    (small : C*(c*h^g) ≤ 1) :
    «D».velocity L μ h C K ≤ ((L+1:ℕ):ℝ)*((|μ| *K+K)*c)*v^(-3/2:ℝ)*«D».seed ∧
    «D».error L h C K ≤ (K*(C*c)^(L+1))*h^(g*((L+1:ℕ):ℝ))*«D».seed := by
  let w := h^«D».exponent
  let ell := Real.sqrt w
  let gain := C*(w/(ell*«D».determinant))
  let sz := fun l : ℕ ↦ gain^l*«D».seed
  have hw : 0 < w := hv.trans_le vw
  have he : 0 < ell := Real.sqrt_pos.2 hw
  have hg : 0 ≤ gain := mul_nonneg (zero_le_one.trans hC) (div_nonneg hw.le (mul_nonneg he.le hd.le))
  have hg₁ : gain ≤ 1 := (mul_le_mul_of_nonneg_left slow (zero_le_one.trans hC)).trans small
  have hsz (l : ℕ) : 0 ≤ sz l := mul_nonneg (pow_nonneg hg _) hseed
  have last := integerReturn_finite_price (L := L) sz (μ := μ) (fast := 1) (CT := K) (Cnor := K)
    (modulated := K) (Ct := C) hh hv vw w1 he hd zero_le_one hK hK hK (zero_le_one.trans hC)
    hc det hc slow small hsz (fun l _ ↦ le_of_eq (by dsimp [sz,gain,w,ell]; rw [pow_succ]; ring))
  constructor
  · let a := (|μ| *K+K)*c*v^(-3/2:ℝ)
    have one (l : Fin (L+1)) : integerReturnRawVelocity μ w «D».determinant 1 K K (sz l.val) ≤ a*«D».seed := by
      have bound := integerReturn_raw_velocity_bound (μ := μ) hv vw w1 hd hc det zero_le_one hK hK (hsz l.val)
      apply (by simpa only [one_mul] using bound : _ ≤ a*sz l.val).trans
      have attenuation : gain ^ l.val ≤ 1 := pow_le_one₀ hg hg₁
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right attenuation hseed).trans_eq (one_mul _)) (by dsimp [a]; positivity)
    calc
      _ ≤ ∑ _l : Fin (L+1), a*«D».seed := Finset.sum_le_sum fun l _ ↦ one l
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [a]; ring
  · simpa only [MixedIntegerWord.error,sz,gain,ell,w,pow_zero,one_mul] using last.2

end Pricing

section Assembly
variable {κ «ι» J S F M : Type*} {n q N : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- The realized lower-order maps determine the three mixed sources. -/
def mixedLowerForcing (T : SymmetricTensorSection (I := IM) (M := M))
    (A B C : QuarticWeight n M) : Fin 3 → TensorSection (I := IM) (M := M) :=
  ![quarticSecondForcing T A,quarticThirdForcing A B,quarticFourthForcing A B C]

def mixedMovementPrice (T c K : ℝ) (m L : ℕ) : ℝ :=
  packetTransitionPrice T (m+2)*((L+1:ℕ):ℝ)*(2*K*c)

def mixedLastPrice (T C c K : ℝ) (m L : ℕ) : ℝ :=
  (∑ a ∈ Finset.range (m+1), packetTransportPrice T a)*(K*(C*c)^(L+1))

def mixedComponentData (W : Fin N → Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (chart : «ι» → OpenPartialHomeomorph M X) (L m : ℕ) (μ h C K T v : ℝ)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ) :=
  integerPacketComponentData chart (fun a ↦ (W a).source) (fun a ↦ (W a).domain) (fun a ↦ (W a).body)
    (fun a ↦ h^(W a).exponent) (fun _ ↦ m+2) (fun a ↦ (W a).carrier)
    (fun a ↦ integerReturnPrincipal j (W a).forcing) (fun a ↦ (W a).velocity L μ h C K)
    (fun a ↦ (W a).velocity L μ h C K) (fun a ↦ (W a).error L h C K) T v m meanValue meanError

/-- The same active set pays the position and the last uncancelled transport.
All transition prices and unit-source prices can be fixed before choosing h. -/
theorem mixedComponentData_charges (W : Fin N → Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (chart : «ι» → OpenPartialHomeomorph M X) (L m : ℕ) {μ h C K T v c g : ℝ}
    (hh : 0 < h) (hμ : |μ| ≤ 1) (hv : 0 < v) (hC : 1 ≤ C) (hK : 0 ≤ K) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (small : C*(c*h^g) ≤ 1) (seed : ∀ a, 0 ≤ (W a).seed)
    (band : ∀ a, let w := h^(W a).exponent
      v ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧ v^(1/2:ℝ) ≤ c*(W a).determinant ∧
        w/(Real.sqrt w*(W a).determinant) ≤ c*h^g)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ) (b : «ι») (z : X) :
    let «D» := mixedComponentData W j chart L m μ h C K T v meanValue meanError
    let I := activeIntegerPacketModes chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z
    (∑ a, «D».packetValue b z a) ≤ mixedMovementPrice T c K m L*v^(-3/2:ℝ)*(∑ a ∈ I, (W a).seed) ∧
    ∀ k ≤ m, (∑ a, «D».packetError b z k a) ≤ mixedLastPrice T C c K m L*h^(g*((L+1:ℕ):ℝ))*(∑ a ∈ I, (W a).seed) := by
  classical
  intro «D» I
  have book := integerPacketComponentData_fee_sum chart (fun a ↦ (W a).source) (fun a ↦ (W a).domain)
    (fun a ↦ (W a).body) (fun a ↦ h^(W a).exponent) (fun _ ↦ m+2) (fun a ↦ (W a).carrier)
    (fun a ↦ integerReturnPrincipal j (W a).forcing) (fun a ↦ (W a).velocity L μ h C K)
    (fun a ↦ (W a).velocity L μ h C K) (fun a ↦ (W a).error L h C K) T v m meanValue meanError b z
  have pos : 0 ≤ packetTransitionPrice T (m+2) := by unfold packetTransitionPrice; positivity
  have tensor (k : ℕ) : 0 ≤ packetTransportPrice T k := by unfold packetTransportPrice; positivity
  have charges (a : Fin N) := (W a).charges L hh hv hC hK hc (seed a) (band a).1
    (band a).2.1 (band a).2.2.1 (band a).2.2.2.1 (band a).2.2.2.2 small (μ := μ)
  have width (a : Fin N) := integerModeWidthCost_of_le (hv.trans_le (band a).1) (band a).1 (m+2)
  have unit : |μ| *K+K ≤ 2*K := by nlinarith [mul_le_mul_of_nonneg_right hμ hK]
  dsimp only [«D», I, mixedComponentData]
  constructor
  · rw [book.1,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    rw [integerModeNativePrice,width a,one_mul,max_self]
    apply (mul_le_mul_of_nonneg_left (charges a).1 pos).trans
    unfold mixedMovementPrice
    calc
      _ = |μ| *K*((W a).seed*(packetTransitionPrice T (m+2)*((L+1:ℕ):ℝ)*c*v^(-3/2:ℝ))) +
          K*((W a).seed*(packetTransitionPrice T (m+2)*((L+1:ℕ):ℝ)*c*v^(-3/2:ℝ))) := by ring
      _ ≤ (2*K)*((W a).seed*(packetTransitionPrice T (m+2)*((L+1:ℕ):ℝ)*c*v^(-3/2:ℝ))) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right unit (mul_nonneg (seed a) (by positivity))
      _ = _ := by ring
  · intro k hk
    rw [book.2 k,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    rw [width a,one_mul]
    have upto : packetTransportPrice T k ≤ ∑ d ∈ Finset.range (m+1), packetTransportPrice T d :=
      Finset.single_le_sum (fun d _ ↦ tensor d) (Finset.mem_range.mpr (by omega))
    apply (mul_le_mul_of_nonneg_left (charges a).2 (tensor k)).trans
    simpa only [mixedLastPrice,mul_assoc] using mul_le_mul_of_nonneg_right upto
      (mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg (mul_nonneg (zero_le_one.trans hC) hc) _))
        (Real.rpow_nonneg hh.le _)) (seed a))

/-- Reconstruct the actual primary patch at each observation and use both
erased tangent slots to count the nonzero incoming character of each mixed
piece. Repetitions are paid by the number of occupied cutoff pieces. -/
theorem mixedComponentData_source_sum {Cut : Type*} [DecidableEq Cut]
    (W : Fin N → Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) (chart : «ι» → OpenPartialHomeomorph M X)
    (domainIn : ∀ a, (W a).domain ⊆ (chart (W a).source).target)
    (bodyIn : ∀ a, (W a).body ⊆ (chart (W a).source).target)
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ)) (i : Fin 3)
    (src : Fin A.count → «ι») (body : Fin A.count → Set X) (primary : Fin A.count → κ)
    (closed : ∀ a, IsClosed ((chart (src a)).symm '' body a))
    (realBody : ∀ a, tsupport (A.realField a) ⊆ (chart (src a)).symm '' body a)
    (imagBody : ∀ a, tsupport (A.imagField a) ⊆ (chart (src a)).symm '' body a)
    (label : ∀ a, ka.label a = Finsupp.single (primary a) 1 ∨ ka.label a = Finsupp.single (primary a) (-1))
    (b : «ι») (z : X) (hz : z ∈ (chart b).target)
    (second : 1 ≤ i.val → ∀ O : Set X, IsOpen O → z ∈ O → PhysicalReturnUsesSource kb (chart b) O
      (fun u v w ↦ -physicalGramCoefficients ka ka (chart b) w u v))
    (third : 2 ≤ i.val → ∀ O : Set X, IsOpen O → z ∈ O → PhysicalReturnUsesSource kc (chart b) O
      (fun u v w ↦ -(physicalGramCoefficients ka kb (chart b) w u v+physicalGramCoefficients kb ka (chart b) w u v)))
    (mask : Fin N → X → ℝ) (read : ∀ a y, y ∈ (W a).domain → (chart (W a).source).symm y ∈ (chart b).source →
      ∀ u v : X, let R := (chart b : M → X) ∘ ((chart (W a).source).symm : X → M)
      let f := fun d e ↦ foldedIntegerSource (integerQuarticForcingTable ka kb kc (chart b)
        (fderiv ℝ R y d) (fderiv ℝ R y e) (R y) i) (W a).label
      integerReturnPrincipal j (W a).forcing u v y = (mask a y : ℂ)*(f u v+f v u)/2)
    (cut : Fin N → Cut) (unique : Function.Injective (fun a ↦ (cut a,(W a).label)))
    {h v P₀ B₀ C₀ p t loss : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hv : 0 < v) (hP : 0 ≤ P₀)
    (hB : 0 ≤ B₀) (hC : 0 ≤ C₀) (hp : 0 ≤ p)
    (many : ((activeIntegerPacketModes chart src body b z).card : ℝ) ≤ P₀*h^(-p))
    (raw : ∀ a, (W a).seed ≤ B₀*h^(-loss)*v^(-3*(i.val:ℝ)/2)) :
    let I := activeIntegerPacketModes chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z
    ((I.image cut).card : ℝ) ≤ C₀*h^(-t) →
    (∑ a ∈ I, (W a).seed) ≤ (C₀*(1+2*P₀)^(i.val+2)*B₀)*
        h^(-(t+((i.val+2:ℕ):ℝ)*p+loss))*v^(-3*(i.val:ℝ)/2) := by
  classical
  intro I cutCount
  obtain ⟨O,openO,center,patch⟩ := exists_primary_patch_at_observation chart src body closed b z hz
  let P := integerObservedPrimaries chart src body primary b z
  have w₁ (y : X) (hy : y ∈ O) (d : X) : IntegerVelocityWordsAt ka P 1 (chart b) y d := by
    apply integerVelocityWords_of_closed_carriers ka P 1 _ y d _ realBody imagBody
    intro a hb
    have act : a ∈ activeIntegerPacketModes chart src body b y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P _).2
      (Or.inr ⟨primary a,Finset.mem_image.mpr ⟨a,patch y hy act,rfl⟩,label a⟩))
  have w₂ (need : 1 ≤ i.val) (y : X) (hy : y ∈ O) (d : X) : IntegerVelocityWordsAt kb P 2 (chart b) y d := by
    apply integerVelocityWords_of_closed_carriers kb P 2 _ y d
      (fun a ↦ tsupport (B.realField a) ∪ tsupport (B.imagField a))
      (fun _ ↦ Set.subset_union_left) (fun _ ↦ Set.subset_union_right)
    intro a active
    rcases second need O openO center y hy a active with zero | ⟨w,hw,u,v,amp⟩
    · rw [zero]; exact integerPrimaryWords_zero_mem P 2
    · by_contra outside
      have opp : -kb.label a ∉ integerPrimaryWords P 2 :=
        fun yes ↦ outside (by simpa using integerPrimaryWords_neg yes)
      have support := physicalGram_integerTableOn ka ka P 1 1 (chart b) w u v (w₁ w hw u) (w₁ w hw v)
      obtain ⟨p₁,q₁⟩ := support _ outside
      obtain ⟨p₂,q₂⟩ := support _ opp
      simp [p₁,q₁,p₂,q₂] at amp
  have w₃ (need : 2 ≤ i.val) := (quartic_velocity_words_of_physical_returns ka kb kc chart src body primary b z O
    patch realBody imagBody label (second (by omega) O openO center) (third need O openO center)).2.2
  have count : (P.card:ℝ) ≤ P₀*h^(-p) :=
    (show (P.card:ℝ) ≤ ((activeIntegerPacketModes chart src body b z).card:ℝ) by
      exact_mod_cast integerObservedPrimaries_card chart src body primary b z).trans many
  apply mixedWord_active_source_price I (I.image cut) cut (fun a ↦ (W a).label) P (i.val+2) i.val
    (fun a ↦ (W a).seed) hh h₁ hv hP hB hC hp count cutCount (fun a ha ↦ Finset.mem_image_of_mem _ ha) _
    unique.injOn (fun a _ ↦ raw a)
  intro a ha
  exact (W a).body_character j (chart (W a).source) (chart b) (domainIn a) (bodyIn a) ka kb kc i P openO
    center hz (Finset.mem_filter.mp ha).2 w₁ w₂ w₃ (mask a) (fun y hy hd _ ↦ read a y hy hd)

/-- Initial rows and the lower-weight carriers in the physical observation
atlas. These are identities against the given maps, the primary supports
and their raw overlap count. No price or response of the new weight appears. -/
structure MixedLowerSources {Cut : Type*} [DecidableEq Cut] (W : Fin N → Word)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (chart : «ι» → OpenPartialHomeomorph M X) (obs : «ι» → Set X)
    {U V Z : QuarticWeight n M} {pu : WeightCarrierTable U} {pv : WeightCarrierTable V} {pz : WeightCarrierTable Z}
    (ku : LiftedWeightCarriers pu (κ →₀ ℤ)) (kv : LiftedWeightCarriers pv (κ →₀ ℤ))
    (kz : LiftedWeightCarriers pz (κ →₀ ℤ)) (i : Fin 3) (cut : Fin N → Cut)
    (h δ P₀ B₀ C₀ p t loss : ℝ) where
  source : Fin U.count → «ι»
  body : Fin U.count → Set X
  primary : Fin U.count → κ
  closed : ∀ a, IsClosed ((chart (source a)).symm '' body a)
  realBody : ∀ a, tsupport (U.realField a) ⊆ (chart (source a)).symm '' body a
  imagBody : ∀ a, tsupport (U.imagField a) ⊆ (chart (source a)).symm '' body a
  label : ∀ a, ku.label a = Finsupp.single (primary a) 1 ∨ ku.label a = Finsupp.single (primary a) (-1)
  second : ∀ b z, z ∈ obs b → 1 ≤ i.val → ∀ O : Set X, IsOpen O → z ∈ O → PhysicalReturnUsesSource kv (chart b) O
    (fun a d w ↦ -physicalGramCoefficients ku ku (chart b) w a d)
  third : ∀ b z, z ∈ obs b → 2 ≤ i.val → ∀ O : Set X, IsOpen O → z ∈ O → PhysicalReturnUsesSource kz (chart b) O
    (fun a d w ↦ -(physicalGramCoefficients ku kv (chart b) w a d+physicalGramCoefficients kv ku (chart b) w a d))
  mask : Fin N → X → ℝ
  read : ∀ b a y, y ∈ (W a).domain → (chart (W a).source).symm y ∈ (chart b).source →
    ∀ u v : X, let R := (chart b : M → X) ∘ ((chart (W a).source).symm : X → M)
    let f := fun d e ↦ foldedIntegerSource (integerQuarticForcingTable ku kv kz (chart b)
      (fderiv ℝ R y d) (fderiv ℝ R y e) (R y) i) (W a).label
    integerReturnPrincipal j (W a).forcing u v y = (mask a y : ℂ)*(f u v+f v u)/2
  unique : Function.Injective (fun a ↦ (cut a,(W a).label))
  many : ∀ b z, z ∈ obs b → ((activeIntegerPacketModes chart source body b z).card : ℝ) ≤ P₀*h^(-p)
  cuts : ∀ b z, z ∈ obs b →
    (((activeIntegerPacketModes chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z).image cut).card:ℝ) ≤ C₀*h^(-t)
  rawSize : ∀ a, (W a).seed ≤ B₀*h^(-loss)*δ^(-3*(i.val:ℝ)/2)

/-- Construct the mixed weight at the original source, using one actual
whole-word field per split character. Both final sums are paid internally.
Only the mean producer, source coefficients and geometric window are read. -/
theorem exists_mixedWeight_of_sources {Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
    [Fintype «ι»] [T2Space M] (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (m L : ℕ) (P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V₀) (hR : 0 ≤ R_B)
    (hF₀ : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
    ∀ (A : BufferedScalarAtlas «ι» n M) (window : «ι» → Set M) (closed : ∀ b, IsClosed (window b))
      (inside : ∀ b, window b ⊆ (A.chart b).source) (center : «ι» → X) (s : {a : ℝ // 0 < a}),
    (s:ℝ) ≤ 1 →
    ∀ (Fbar : M → Y), ContMDiff IM IY ∞ Fbar →
    ∀ (μ h α c g : ℝ), μ ≠ 0 → |μ| ≤ 1 → 0 < h → h ≤ 1 → 0 ≤ α → α ≤ 1/100 → 0 ≤ c →
      3 ≤ g*((L+1:ℕ):ℝ) → C*(c*h^g) ≤ 1 →
    ∀ (N : ℕ) (W : Fin N → Word) (cut : Fin N → Cut)
      (T₀ : SymmetricTensorSection (I := IM) (M := M)) (U V Z : QuarticWeight n M)
      (pu : WeightCarrierTable U) (pv : WeightCarrierTable V) (pz : WeightCarrierTable Z)
      (ku : LiftedWeightCarriers pu (κ →₀ ℤ)) (kv : LiftedWeightCarriers pv (κ →₀ ℤ))
      (kz : LiftedWeightCarriers pz (κ →₀ ℤ)) (i : Fin 3) (P : QuarticMeanField n M)
      (primaryRate seedRate cutRate p t loss meanMove meanLast : ℝ),
    0 ≤ primaryRate → 0 ≤ seedRate → 0 ≤ cutRate → 0 ≤ p → t+((i.val+2:ℕ):ℝ)*p+loss ≤ 1/40 →
    let δ := h^α
    let chart := A.nativeCharts center s
    let obs := A.observationSet center s
    let G := (s:ℝ)⁻¹ • Fbar
    let T := A.integerPacketTransitionCost window closed inside m
    let H := mixedLowerForcing T₀ U V Z i
    let price := cutRate*(1+2*primaryRate)^(i.val+2)*seedRate
    let move := meanMove+mixedMovementPrice T c K m L*price
    let last := meanLast+mixedLastPrice T C c K m L*price
    (∀ a, (W a).Raw j β basis (chart (W a).source) G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ (m+3+L)) →
    (∀ a, (chart (W a).source).symm '' (W a).outerBody ⊆ window (W a).source) →
    (∀ a, let w := h^(W a).exponent
      δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧ δ^(1/2:ℝ) ≤ c*(W a).determinant ∧
        w/(Real.sqrt w*(W a).determinant) ≤ c*h^g) →
    MixedLowerSources W j chart obs ku kv kz i cut h δ primaryRate seedRate cutRate p t loss →
    ∀ (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ),
    let «D» := mixedComponentData W j chart L m μ h C K T δ meanValue meanError
    «D».MeanReady chart obs H G μ δ m P →
    (∀ b z, z ∈ obs b → (Real.sqrt h)^(i.succ.val+1)*meanValue b z ≤
      meanMove*(h^(((i.succ.val:ℝ)+1)/2-1/40)*δ^(-3*(i.succ.val:ℝ)/2))) →
    (∀ b z, z ∈ obs b → ∀ k ≤ m, (Real.sqrt h)^(i.succ.val+1)*meanError b z k ≤ meanLast*h^(2+1/8:ℝ)) →
    ∃ modes : Fin N → QuarticModeField n M,
      let out := QuarticWeight.fromComponents (fun a ↦ h^(W a).exponent) P modes
      (∀ a, ∃ piece : PhysicalReturnWordPiece S q G (chart (W a).source) (W a).label (W a).phase (W a).wavelength,
        piece.geometry = (W a).geometry j (chart (W a).source) G μ h ∧ piece.firstSource = (W a).forcing ∧
        piece.domain = (W a).domain ∧ piece.body = (W a).body ∧ piece.paid.mode = modes a) ∧
      QuarticComponentSolve chart obs i.succ H Fbar m (Real.sqrt h) ((s:ℝ)*μ) h δ move last {out} ∧
      ∀ b z, z ∈ obs b → Nonempty (QuarticWeightPrices i.succ H out Fbar (chart b) z m
        (Real.sqrt h) ((s:ℝ)*μ) h δ move last) := by
  classical
  obtain ⟨C,K,hC,hK,buy⟩ := exists_mixedWord_supplier (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis m L P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR hF₀ hE hcG hG₀
  refine ⟨C,K,hC,hK,?_⟩
  intro A window closed inside center s hs Fbar hF μ h α c g hμ unit hh h₁ ha ha₁ hc depth small
    N W cut T₀ U V Z pu pv pz ku kv kz i P primaryRate seedRate cutRate p t loss meanMove meanLast
    hpr hsr hcr hp reserve δ chart obs G T H price move last raw inWindow band lower meanValue meanError
    «D» mean mMove mLast
  have hv : 0 < δ := Real.rpow_pos_of_pos hh α
  have hv₁ : δ ≤ 1 := Real.rpow_le_one hh.le h₁ ha
  have hT : 0 ≤ T := zero_le_one.trans (A.integerPacketTransitionCost_spec window closed inside m).1
  have hprice : 0 ≤ price := by dsimp [price]; positivity
  have hMove : 0 ≤ mixedMovementPrice T c K m L := by unfold mixedMovementPrice packetTransitionPrice; positivity
  have hLast : 0 ≤ mixedLastPrice T C c K m L := by
    have hCC : 0 ≤ C := zero_le_one.trans hC
    unfold mixedLastPrice packetTransportPrice
    positivity
  have incl (a : Fin N) : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing (raw a).compact.isClosed (raw a).input.2.2.1
  have comp (a : Fin N) : IsCompact (W a).body := (raw a).compact.of_isClosed_subset isClosed_closure (incl a)
  have sampled (a : Fin N) := (incl a).trans (raw a).sampledBody
  have into (a : Fin N) := (sampled a).trans ((raw a).sample.trans (raw a).inChart)
  have charges (b : «ι») (z : X) (hz : z ∈ obs b) (k : ℕ) (hk : k ≤ m) := by
    let I := activeIntegerPacketModes chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z
    have htarget : z ∈ (chart b).target := nativeOuterCutoff_support_in_chart (A.supportCutoff b) _ _ hz
    have source := mixedComponentData_source_sum W j chart (fun a ↦ (raw a).inChart) into ku kv kz i
      lower.source lower.body lower.primary lower.closed lower.realBody lower.imagBody lower.label b z htarget
      (lower.second b z hz) (lower.third b z hz) lower.mask (lower.read b) cut lower.unique hh h₁ hv
      hpr hsr hcr hp (lower.many b z hz) lower.rawSize (lower.cuts b z hz)
    have ledger := mixedComponentData_charges W j chart L m hh unit hv hC hK hc hT small
      (fun a ↦ (raw a).seed_pos.le) band meanValue meanError b z
    exact integerReturn_quartic_purchase (r := i.val) (L := L) (S := ∑ a ∈ I, (W a).seed)
      hh h₁ ha ha₁ (by omega) hprice hMove hLast reserve depth source ledger.1 (ledger.2 k hk)
  have movement (b : «ι») (z : X) (hz : z ∈ obs b) :
      |Real.sqrt h|^(i.succ.val+1)*(«D».meanValue b z + ∑ a, «D».packetValue b z a) ≤
        move*(h^(((i.succ.val:ℝ)+1)/2-1/40)*δ^(-3*(i.succ.val:ℝ)/2)) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (mMove b z hz) (charges b z hz 0 (Nat.zero_le m)).1).trans_eq (add_mul _ _ _).symm
  have comparison (b : «ι») (z : X) (hz : z ∈ obs b) (k : ℕ) (hk : k ≤ m) :
      |Real.sqrt h|^(i.succ.val+1)*(«D».meanError b z k + ∑ a, «D».packetError b z k a) ≤ last*h^(2+1/8:ℝ) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (mLast b z hz k hk) (charges b z hz k hk).2).trans_eq (add_mul _ _ _).symm
  have smoothG : ContMDiff IM IY ∞ G := contMDiff_const_rescale Fbar hF (s : ℝ)⁻¹
  let geo (a : Fin N) : IntegerWordGeometry S n q := (W a).geometry j (chart (W a).source) G μ h
  let tr (a : Fin N) := integerReturnCovectors (W a).B (geo a).mixed ((geo a).rows (W a).forcing L)
  let positions (a : Fin N) := (geo a).positions (W a).forcing (W a).carrier
  have solved (a : Fin N) := buy (W a) (chart (W a).source)
    (nativeChart_mem_maximalAtlas (A.smoothChart _) _ _) G smoothG μ h hμ hh (band a).2.2.1 (band a).2.1 (raw a)
  let packet (a : Fin N) := (solved a).some
  let modes (a : Fin N) := (packet a).mode
  have vel (a : Fin N) : 0 ≤ (W a).velocity L μ h C K := by
    have hw := Real.rpow_pos_of_pos hh (W a).exponent
    have hd := (band a).2.2.1
    have ss := (raw a).seed_pos
    have cc := zero_le_one.trans hC
    dsimp [MixedIntegerWord.velocity,integerReturnRawVelocity]
    positivity
  have err (a : Fin N) : 0 ≤ (W a).error L h C K := by
    have hw := Real.rpow_pos_of_pos hh (W a).exponent
    have hd := (band a).2.2.1
    have ss := (raw a).seed_pos
    have cc := zero_le_one.trans hC
    dsimp [MixedIntegerWord.error,integerReturnRawError]
    positivity
  have actual (a : Fin N) : «D».ModeReady chart obs Fbar ((s:ℝ)*μ) δ m a (modes a) := by
    apply (physicalIntegerMode_ready A window closed inside center s hs Fbar hF μ δ hv hv₁ m
      (fun a ↦ (W a).source) (fun a ↦ (W a).domain) (fun a ↦ (W a).body) (fun a ↦ h^(W a).exponent)
      (fun _ ↦ m+2) (fun a ↦ (W a).carrier) (fun a ↦ integerReturnPrincipal j (W a).forcing)
      (fun a ↦ (W a).velocity L μ h C K) (fun a ↦ (W a).velocity L μ h C K) (fun a ↦ (W a).error L h C K)
      meanValue meanError a (W a).samples (tr a).1 (tr a).2
      (∑ d : Fin (L+1), (positions a d.val).1) (∑ d : Fin (L+1), (positions a d.val).2)
      (raw a).openDomain (comp a) (sampled a) (raw a).sample (raw a).inChart
      ((Set.image_mono (incl a)).trans (inWindow a)) le_rfl (vel a) (err a) _ (packet a)).1
    intro y hy hout u v
    obtain ⟨h₁,h₂⟩ := mixedWordBody_exterior (W a).forcing hy hout
    simp [integerReturnPrincipal,h₁,h₂]
  have completed : QuarticComponentSolve chart obs i.succ H Fbar m (Real.sqrt h) ((s:ℝ)*μ) h δ move last
      {QuarticWeight.fromComponents (fun a ↦ h^(W a).exponent) P modes} := by
    refine ⟨N,«D»,{P},fun _ a ↦ {modes a},?_,movement,comparison,?_,?_⟩
    · rintro outWeight ⟨P',hP,V',hV,eq⟩
      have ep : P' = P := hP
      have ev : V' = modes := funext fun a ↦ hV a
      subst P' V'
      exact eq
    · exact ⟨P,rfl,QuarticComponentData.MeanReady.of_normalized_reference «D» chart obs H s Fbar hF μ δ m P mean⟩
    · intro P' hP hReady a
      exact ⟨modes a,rfl,actual a⟩
  obtain ⟨out,eq,prices⟩ := completed.exists_weight
  refine ⟨modes,?_,completed,by simpa only [Set.mem_singleton_iff.mp eq] using prices⟩
  intro a
  let piece : PhysicalReturnWordPiece S q G (chart (W a).source) (W a).label (W a).phase (W a).wavelength :=
    { geometry := geo a, sameReference := rfl, firstSource := (W a).forcing, domain := (W a).domain,
      observed := (W a).samples, body := (W a).body, openDomain := (raw a).openDomain,
      inChart := (raw a).inChart, depth := L, grade := m+2, value := (W a).velocity L μ h C K,
      velocity := (W a).velocity L μ h C K, error := (W a).error L h C K, paid := packet a }
  exact ⟨piece,rfl,rfl,rfl,rfl,rfl⟩

end Assembly

#print axioms mixedWordBody_overlap
#print axioms exists_mixedWord_supplier
#print axioms MixedIntegerWord.body_character
#print axioms mixedComponentData_charges
#print axioms mixedComponentData_source_sum
#print axioms exists_mixedWeight_of_sources

section InstalledWord
variable {κ «ι» S F M : Type*} {n q N : ℕ} [DecidableEq κ] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- Retain every index and both placement prices of the purchased word.
The fields are the actual finite envelope sums computed by the inverse. -/
def MixedIntegerWord.purchasedPiece («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (e : OpenPartialHomeomorph M X) (G : M → Y) (m L : ℕ) (μ h C K : ℝ)
    (openDomain : IsOpen «D».domain) (inChart : «D».domain ⊆ e.target)
    (paid : «D».sourcePlaced j e G m L μ h C K) :
    PhysicalReturnWordPiece S q G e «D».label «D».phase «D».wavelength where
  geometry := «D».geometry j e G μ h
  sameReference := rfl
  firstSource := «D».forcing
  domain := «D».domain
  observed := «D».samples
  body := «D».body
  openDomain := openDomain
  inChart := inChart
  depth := L
  grade := m+2
  value := «D».velocity L μ h C K
  velocity := «D».velocity L μ h C K
  error := «D».error L h C K
  paid := paid.some

/-- The real and imaginary fields of the same returned piece have the
same charged price at every observation. The common grade, chart, body,
source, depth, terminal transport and fees are recorded in the piece. -/
theorem mixedPurchasedPiece_ready (W : Fin N → Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (A : BufferedScalarAtlas «ι» n M) (window : «ι» → Set M) (closed : ∀ b, IsClosed (window b))
    (inside : ∀ b, window b ⊆ (A.chart b).source) (center : «ι» → X) (s : {a : ℝ // 0 < a})
    (hs : (s:ℝ) ≤ 1) (Fbar : M → Y) (hF : ContMDiff IM IY ∞ Fbar) (m L : ℕ)
    (μ h C K δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ) (a : Fin N) :
    let «D» := W a
    let chart := A.nativeCharts center s
    let e := chart «D».source
    let G := (s:ℝ)⁻¹ • Fbar
    let data := mixedComponentData W j chart L m μ h C K (A.integerPacketTransitionCost window closed inside m)
      δ meanValue meanError
    ∀ (op : IsOpen «D».domain) (ic : «D».domain ⊆ e.target), IsCompact «D».body → «D».body ⊆ «D».samples →
    «D».samples ⊆ «D».domain → e.symm '' «D».body ⊆ window «D».source →
    0 ≤ «D».velocity L μ h C K → 0 ≤ «D».error L h C K →
    ∀ paid : «D».sourcePlaced j e G m L μ h C K,
    let piece := «D».purchasedPiece j e G m L μ h C K op ic paid
    data.ModeReady chart (A.observationSet center s) Fbar ((s:ℝ)*μ) δ m a piece.paid.mode ∧
      ∀ b z, z ∈ A.observationSet center s b →
        NativePacketBound (chart b) z (m+2) δ piece.paid.mode.realField (data.packetValue b z a) ∧
        NativePacketBound (chart b) z (m+2) δ piece.paid.mode.imagField (data.packetValue b z a) := by
  intro «D» chart e G data op ic comp ks sz win vel err paid piece
  let geo : IntegerWordGeometry S n q := «D».geometry j e G μ h
  let tr := integerReturnCovectors «D».B geo.mixed (geo.rows «D».forcing L)
  let positions := geo.positions «D».forcing «D».carrier
  have out (y : X) (hy : y ∈ «D».domain) (absent : y ∉ «D».body) (u v : X) :
      integerReturnPrincipal j «D».forcing u v y = 0 := by
    obtain ⟨zero₁,zero₂⟩ := mixedWordBody_exterior «D».forcing hy absent
    simp [integerReturnPrincipal,zero₁,zero₂]
  have ok := physicalIntegerMode_ready A window closed inside center s hs Fbar hF μ δ hδ hδ₁ m
    (fun x ↦ (W x).source) (fun x ↦ (W x).domain) (fun x ↦ (W x).body) (fun x ↦ h^(W x).exponent)
    (fun _ ↦ m+2) (fun x ↦ (W x).carrier) (fun x ↦ integerReturnPrincipal j (W x).forcing)
    (fun x ↦ (W x).velocity L μ h C K) (fun x ↦ (W x).velocity L μ h C K) (fun x ↦ (W x).error L h C K)
    meanValue meanError a «D».samples tr.1 tr.2 (∑ d : Fin (L+1), (positions d.val).1)
    (∑ d : Fin (L+1), (positions d.val).2) op comp ks sz ic win le_rfl vel err out piece.paid
  exact ⟨ok.1,fun b z hz ↦ ⟨(ok.1 b z hz).1,ok.2 b z hz⟩⟩

end InstalledWord

#print axioms MixedIntegerWord.purchasedPiece
#print axioms mixedPurchasedPiece_ready
#print axioms MixedIntegerWord.Raw
#print axioms MixedIntegerWord.Raw.mk

end CriticalEmbedding.Convergence
end

