import CriticalEmbedding.Endpoint.NativePrimaryMaterialFamily
import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature

/-! Realize the angular mark on one neighborhood of the original
sampling segments. The cutoff acts on the native five entries, so the
width and weight of a drawn mark are globally constant. The center is
held fixed throughout the angular estimate. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open PrimaryGaussianTransport
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev broadMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev broadMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev broadMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] broadMapNorm broadMapSeminorm broadMapSpace

private abbrev broadMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev broadMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := broadMapNorm A B
  infer_instance

attribute [local instance 2300] broadMapOpNorm broadMapTopology

private abbrev broadDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] broadDualSeminorm

private abbrev broadFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev broadFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] broadFormNorm broadFormSeminorm

private abbrev broadFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] broadFormSpace

namespace SpatialGaussianFamily

variable {n : ℕ} {τ Θ Y : Type*} [Fintype τ] [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
local notation "X" => CriticalEmbedding.E n
local notation "Ang" => EuclideanSpace ℝ τ
local notation "Pos" => {s : ℝ // 0 < s}

abbrev BroadShape (n : ℕ) :=
  StrongDual ℝ (CriticalEmbedding.E n) × ChartForm (CriticalEmbedding.E n) ×
    ChartForm (CriticalEmbedding.E n) × CriticalEmbedding.E (criticalDim n) ×
    CriticalEmbedding.E (criticalDim n)

def broadEntries {s : ℕ} (l : Fin s) (v : PolynomialMark (Fin s) n (criticalDim n)) :
    BroadShape n :=
  (v.frequency,v.damping,v.chirp,v.realCoeff l,v.imagCoeff l)

def broadMark (s : ℕ) (d : Pos) (v : BroadShape n) :
    PolynomialMark (Fin s) n (criticalDim n) :=
  ⟨d,1,v.1,v.2.1,v.2.2.1,fun _ => v.2.2.2.1,fun _ => v.2.2.2.2⟩

private theorem read_broad_jet {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Ang →L[ℝ] Y) (f : Y → Z) (reg : ContDiff ℝ ∞ f)
    (b : Ang) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (f ∘ L) b‖ ≤ ‖iteratedFDeriv ℝ j f (L b)‖ * ‖L‖^j := by
  rw [L.iteratedFDeriv_comp_right reg b (by simp : (j:ℕ∞ω) ≤ ∞)]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ j f (L b)).norm_compContinuousLinearMap_le (fun _ : Fin j => L)

private theorem smooth_broad_mark (s : ℕ) (d : Pos) (f : Ang × X → BroadShape n)
    (reg : ContDiff ℝ ∞ f) : PolynomialMarkSmooth (broadMark s d ∘ f) :=
  ⟨contDiff_const,contDiff_const,reg.fst,reg.snd.fst,reg.snd.snd.fst,
    fun _ => reg.snd.snd.snd.fst,fun _ => reg.snd.snd.snd.snd⟩

/-- The first argument of the smooth native shape is the actual shift,
already translated by the field offset in the formula for its value.
Only shifts along the original rays and centers on the purchased compact
set enter the estimate. The extension is made before pulling back along
the angle projection. -/
theorem realize_broad_mark (s m : ℕ) (d : Pos)
    (coords : Θ → τ → ℝ) (cc : Continuous coords) (ρ : ℝ) (hr : 0 ≤ ρ)
    (L : Ang →L[ℝ] Y) {B : ℝ} (one : 1 ≤ B) (cost : ‖L‖ ≤ B)
    (K : Set X) (compact : IsCompact K)
    (shape : X → Y → BroadShape n) {U : Set (Y × X)} (op : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ (fun p : Y × X => shape p.2 p.1) U)
    (rays : ∀ x ∈ K, ∀ θ, ∀ t ∈ Icc 0 ρ, (t • L (angularVector coords θ),x) ∈ U)
    (c price : ℝ)
    (frozen : ∀ x ∈ K, ∀ θ, ∀ t ∈ Icc 0 ρ, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (shape x) (t • L (angularVector coords θ))‖ ≤ price)
    (damping : ∀ x ∈ K, ∀ θ, ∀ t ∈ Icc 0 ρ, ∀ y : X,
      c*‖y‖^2 ≤ (shape x (t • L (angularVector coords θ))).2.1 y y) :
    let zone := contractedAngularBody coords 0 ρ
    ∃ mark : Ang × X → PolynomialMark (Fin s) n (criticalDim n),
      PolynomialMarkSmooth mark ∧ (∀ p, (mark p).width = d) ∧ (∀ p, (mark p).weight = 1) ∧
      (∀ x ∈ K, ∀ θ, mark (0+ρ • angularVector coords θ,x) =
        broadMark s d (shape x (ρ • L (angularVector coords θ)))) ∧
      (∀ b ∈ zone, ∀ x ∈ K, ∀ y : X, c*‖y‖^2 ≤ (mark (b,x)).damping y y) ∧
      (∀ l : Fin s, ∀ b ∈ zone, ∀ x ∈ K, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun t => broadEntries l (mark (t,x))) b‖ ≤ price * B^m) := by
  intro zone
  let lift := fun p : Ang × X => (L p.1,p.2)
  let raw := fun p : Y × X => shape p.2 p.1
  have sl : ContDiff ℝ ∞ lift := (L.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have native (b : Ang) (hb : b ∈ zone) :
      ∃ θ, ∃ t ∈ Icc 0 ρ, L b = t • L (angularVector coords θ) := by
    obtain ⟨⟨t,θ⟩,mem,rfl⟩ := hb
    exact ⟨θ,t,mem.1,by simp only [zero_add,map_smul]⟩
  have ck : IsCompact (lift '' (zone ×ˢ K)) :=
    ((contractedAngularBody_compact coords cc 0 ρ).prod compact).image sl.continuous
  have inside : lift '' (zone ×ˢ K) ⊆ U := by
    rintro _ ⟨⟨b,x⟩,⟨hb,hx⟩,rfl⟩
    obtain ⟨θ,t,ht,eq⟩ := native b hb
    change (L b,x) ∈ U
    rw [eq]
    exact rays x hx θ t ht
  obtain ⟨buffer⟩ := exists_nativeMaterialBuffer _ _ ck op inside
  let f := buffer.extend raw
  have sf : ContDiff ℝ ∞ f := buffer.extend_smooth op raw smooth
  let mark := broadMark s d ∘ (f ∘ lift)
  have agree (b : Ang) (hb : b ∈ zone) (x : X) (hx : x ∈ K) :
      f =ᶠ[𝓝 (L b,x)] raw :=
    buffer.extend_germ raw (buffer.includes ⟨(b,x),⟨hb,hx⟩,rfl⟩)
  refine ⟨mark,smooth_broad_mark s d _ (sf.comp sl),fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · intro x hx θ
    have mem : 0+ρ • angularVector coords θ ∈ zone :=
      ⟨(ρ,θ),⟨⟨hr,le_rfl⟩,mem_univ _⟩,rfl⟩
    change broadMark s d (f (L (0+ρ • angularVector coords θ),x)) = _
    rw [(agree _ mem x hx).self_of_nhds,zero_add,map_smul]
  · intro b hb x hx y
    obtain ⟨θ,t,ht,eq⟩ := native b hb
    change c*‖y‖^2 ≤ (f (L b,x)).2.1 y y
    rw [(agree b hb x hx).self_of_nhds,eq]
    exact damping x hx θ t ht y
  · intro l b hb x hx j hj
    obtain ⟨θ,t,ht,eq⟩ := native b hb
    let slice := fun u : Y => f (u,x)
    have reg : ContDiff ℝ ∞ slice := sf.comp (contDiff_id.prodMk contDiff_const)
    have germ : slice =ᶠ[𝓝 (L b)] shape x :=
      (agree b hb x hx).comp_tendsto
        ((continuous_id.prodMk (continuous_const (y:=x))).tendsto (L b))
    have upper : ‖iteratedFDeriv ℝ j slice (L b)‖ ≤ price := by
      rw [(germ.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds,eq]
      exact frozen x hx θ t ht j hj
    exact (read_broad_jet L slice reg b j).trans (mul_le_mul upper
      ((pow_le_pow_left₀ (norm_nonneg _) cost j).trans (pow_le_pow_right₀ one hj))
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans upper))

#print axioms realize_broad_mark
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
