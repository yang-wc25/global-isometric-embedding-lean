import CriticalEmbedding.Feedback.PurchasedLetterResonance
import CriticalEmbedding.Feedback.PurchasedMixedLinearity

/-!
# Pass a selected letter's moment through the original mixed inverse

The observation set can shrink to a closed annulus without changing
the kernel patch or the solving domain. The only weight is a scalar
upper bound on that set. The two different source orders refer to
the same split of the original physical mode.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology InnerProductSpace NNReal
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1
open Installation.NativeAccelerationJets CriticalEmbedding.Phase1 Correction.IntegerCarriers

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {«ι» J S V : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Word" => MixedIntegerWord κ «ι» S V n q
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)
local notation "Pos" => {t : ℝ // 0 < t}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

/-- Restore the entire solving domain after reading the contributing
slots near the support of the *original* cutoff. -/
theorem purchased_mask_jet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω O Z : Set X} {N : ℕ} {ell : Pos} {fee : ℝ} {mask : X → ℝ} {f : X → W}
    (op : IsOpen O) (cover : Ω ∩ tsupport mask ⊆ O)
    (off : ∀ y, mask y = 0 → f y = 0)
    (jet : ForcingJet N ell O (Z ∩ tsupport mask) f fee) :
    ForcingJet N ell Ω Z f fee := by
  have gone (z : X) (outside : z ∉ tsupport mask) : f =ᶠ[𝓝 z] fun _ => (0 : W) :=
    (notMem_tsupport_iff_eventuallyEq.mp outside).mono (fun y hy => off y hy)
  have regular : ContDiffOn ℝ ∞ f Ω := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases active : z ∈ tsupport mask
    · exact jet.smooth.contDiffAt (op.mem_nhds (cover ⟨hz,active⟩))
    exact contDiffAt_const.congr_of_eventuallyEq (gone z active)
  refine ⟨regular,regular.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk z hz
  by_cases active : z ∈ tsupport mask
  · exact jet.budget.2.2 k hk z ⟨hz,active⟩
  rw [((gone z active).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,
    Pi.zero_apply,norm_zero,mul_zero]
  exact jet.budget.2.1

/-- The high-order receipt uses the unit blank of exactly this word.
Changing its zero input to the existing positive seed is free at all
orders. No other field of the record changes. -/
theorem purchased_reseed_blank
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ V} {R : MixedInverseRates} {src : Word}
    {e : OpenPartialHomeomorph M X} {G : M → Y} {μ h : ℝ} {N : ℕ} (hp : 0 < h)
    (positive : 0 < src.seed)
    (receipt : R.words j β basis ({src.blank with seed := 1} : Word) e G μ h N) :
    R.words j β basis src.blank e G μ h N := by
  let ell : Pos := ⟨Real.sqrt (h^src.exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hp _)⟩
  have zero : ForcingJet N ell src.domain src.samples (0 : X → StrongDual ℝ S) src.seed :=
    ForcingJet.zero.increase positive.le
  have empty : IntegerReturnInput src.domain src.samples src.outerBody ell N src.seed ((0,0) : Rows) :=
    ⟨zero.smooth,zero.smooth,fun _ _ _ => ⟨rfl,rfl⟩,
      fun k hk z hz => ⟨zero.budget.2.2 k hk z hz,zero.budget.2.2 k hk z hz⟩⟩
  exact { receipt with seed_pos := positive, input := empty }

/-- Restrict the second geometry invoice to the order of the first.
The determinant and actual nonzero rows come from the original invoice.
The word, domain, measured samples and purchased placement do not change. -/
theorem purchased_installed_rows
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ V} {low high : MixedInverseRates} {src : Word}
    {e : OpenPartialHomeomorph M X} {G : M → Y} {μ h : ℝ} {N K : ℕ}
    (raw : low.words j β basis src e G μ h N)
    (receipt : high.words j β basis ({src.blank with seed := 1} : Word) e G μ h K)
    (fit : N ≤ K) :
    high.words j β basis src e G μ h N := by
  have geometry := receipt.forcingOrder fit
  exact { geometry with seed_pos := raw.seed_pos, input := raw.input, det := raw.det }

/-- A retained original letter gives the necessary inequality between
the two native widths, without choosing the exponent a second time. -/
theorem purchased_retained_width
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ V} {R : MixedInverseRates} {src : Word}
    {e : OpenPartialHomeomorph M X} {G : M → Y} {μ h : ℝ} {N : ℕ}
    (raw : R.words j β basis src e G μ h N) (l : κ) (marked : src.label l ≠ 0)
    (d₀ d₂ : Pos) (wave : src.wavelength l = (d₀:ℝ)^2)
    (clock : (d₂:ℝ)^2 = 2*(d₀:ℝ)^2) :
    Real.sqrt (h^src.exponent) ≤ (d₀:ℝ) ∧ Real.sqrt (h^src.exponent) ≤ (d₂:ℝ) := by
  have fast := raw.fastest l (Finsupp.mem_support_iff.mpr marked)
  rw [wave] at fast
  have first : Real.sqrt (h^src.exponent) ≤ (d₀:ℝ) := (Real.sqrt_le_iff).mpr ⟨d₀.property.le,fast⟩
  have second : (d₀:ℝ) ≤ d₂ := by
    apply (sq_le_sq₀ d₀.property.le d₂.property.le).mp
    rw [clock]
    linarith only [sq_nonneg (d₀:ℝ)]
  exact ⟨first,first.trans second⟩

private theorem purchased_input_subset {Ω Z W K : Set X} {ell : ℝ} {N : ℕ} {a : ℝ} {T : Rows}
    (input : IntegerReturnInput Ω Z K ell N a T) (sub : W ⊆ Z) :
    IntegerReturnInput Ω W K ell N a T :=
  ⟨input.1,input.2.1,input.2.2.1,fun k hk z hz => input.2.2.2 k hk z (sub hz)⟩

/-- Separate the actual installed mode once, before the letter, owner,
radius and moment are selected. Either clock can be read on its own
annulus without requiring the other source at that order. -/
theorem purchased_mixed_inheritance [Fintype «ι»] [T2Space M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m high L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ early late : ℝ≥0, 1 ≤ gain ∧
      ∀ (src : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ : ℝ), μ ≠ 0 → |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h^src.exponent
      δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*src.determinant →
      gain*(w/(Real.sqrt w*src.determinant)) ≤ 1 →
      ∀ raw : R.words j β basis src e G μ h (m+3+L),
      R.words j β basis ({src.blank with seed := 1} : Word) e G μ h (high+3+L) →
      ∀ (stored : ℕ) (C K : ℝ) (paid : src.sourcePlaced j e G stored L μ h C K),
      let p := src.purchasedPiece j e G stored L μ h C K raw.openDomain raw.inChart paid
      let ell : {s : ℝ // 0 < s} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ∀ (A B : Rows) (a b : ℝ), 0 < a → 0 < b → m ≤ high →
      IntegerReturnInput src.domain src.samples src.outerBody ell (high+3+L) a A →
      IntegerReturnInput src.domain src.samples src.outerBody ell (m+3+L) b B →
      (∀ z ∈ src.domain, src.forcing.1 z = A.1 z+B.1 z ∧ src.forcing.2 z = A.2 z+B.2 z) →
      ∃ U V₁ : QuarticModeField n M,
        p.paid.mode.realField = U.realField + V₁.realField ∧
        p.paid.mode.imagField = U.imagField + V₁.imagField ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ U.imagField ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ V₁.imagField ∧
        tsupport U.realField ⊆ e.symm '' src.outerBody ∧ tsupport U.imagField ⊆ e.symm '' src.outerBody ∧
        tsupport V₁.realField ⊆ e.symm '' src.outerBody ∧ tsupport V₁.imagField ⊆ e.symm '' src.outerBody ∧
        (∀ {W : QuarticWeight n M} (tab : WeightCarrierTable W) (i : Fin W.count),
          W.realField i = p.paid.mode.realField → W.imagField i = p.paid.mode.imagField →
          ∀ (ob : OpenPartialHomeomorph M X) (z : X), fullIntegerVelocityOperators tab ob z (some i) =
            purchasedMixedVelocity ob (tab.phase i) U z + purchasedMixedVelocity ob (tab.phase i) V₁ z) ∧
        let first := purchasedMixedVelocity e src.carrier U
        let last := purchasedMixedVelocity e src.carrier V₁
        let fee₁ := (early:ℝ)*δ^(-3/2:ℝ)*a
        let fee₂ := (late:ℝ)*δ^(-3/2:ℝ)*b
        (ForcingJet (high+2) ell src.domain src.samples (fun z => (first z).1) fee₁ ∧
          ForcingJet (high+2) ell src.domain src.samples (fun z => (first z).2) fee₁ ∧
          ForcingJet (m+2) ell src.domain src.samples (fun z => (last z).1) fee₂ ∧
          ForcingJet (m+2) ell src.domain src.samples (fun z => (last z).2) fee₂) ∧
        ∀ l : κ, src.label l ≠ 0 → ∀ (owner : X → X) (center : X) (d₀ d₂ : Pos),
          src.wavelength l = (d₀:ℝ)^2 → (d₂:ℝ)^2 = 2*(d₀:ℝ)^2 →
          (ell:ℝ) ≤ d₀ ∧ (ell:ℝ) ≤ d₂ ∧
          ∀ r > (0:ℝ), ∀ p : ℕ,
            let annulus := src.samples ∩ {z | r ≤ ‖(d₂:ℝ)⁻¹ • (owner z-center)‖}
            let weight := purchasedLetterDivisor l r p src.label
            ∀ Z : Set X, Z ⊆ annulus →
            ((ForcingJet (high+3+L) ell src.domain Z A.1 (a/weight) ∧
              ForcingJet (high+3+L) ell src.domain Z A.2 (a/weight)) →
              ForcingJet (high+2) ell src.domain Z (fun z => (first z).1) (fee₁/r^p) ∧
              ForcingJet (high+2) ell src.domain Z (fun z => (first z).2) (fee₁/r^p)) ∧
            ((ForcingJet (m+3+L) ell src.domain Z B.1 (b/weight) ∧
              ForcingJet (m+3+L) ell src.domain Z B.2 (b/weight)) →
              ForcingJet (m+2) ell src.domain Z (fun z => (last z).1) (fee₂/r^p) ∧
              ForcingJet (m+2) ell src.domain Z (fun z => (last z).2) (fee₂/r^p)) := by
  obtain ⟨gain,early,late,one,split⟩ := purchased_mixed_clock_split
    (κ:=κ) (M:=M) («ι»:=«ι») (q:=q) j β basis R m high L det
  refine ⟨gain,early,late,one,?_⟩
  intro src e he G smooth μ h δ nz bound hp dp w dw w1 floor small raw receipt
    stored C K paid piece ell A B a b ha hb enough left right same
  have geom : R.words j β basis src.blank e G μ h (high+3+L) :=
    purchased_reseed_blank (src:=src) hp raw.seed_pos receipt
  obtain ⟨U,V₁,real,imag,su,sv,ru,iu,rv,iv,read,jets⟩ :=
    split src e he G smooth μ h δ nz bound hp dp dw w1 floor small raw geom
      stored C K paid A B a b ha hb enough left right same
  refine ⟨U,V₁,real,imag,su,sv,ru,iu,rv,iv,read,?_⟩
  intro first last fee₁ fee₂
  refine ⟨jets src.samples Subset.rfl a b ha hb left right,?_⟩
  intro l marked owner center d₀ d₂ wave clock
  have width := purchased_retained_width raw l marked d₀ d₂ wave clock
  refine ⟨width.1,width.2,?_⟩
  intro r hr p annulus weight Z sub
  have obs : Z ⊆ src.samples := fun _ hz => (sub hz).1
  constructor
  · intro annular
    obtain ⟨positive,input⟩ := purchased_letter_input (rows:=A) (p:=p) (fee:=a)
      left.2.2.1 marked hr ha le_rfl annular
    have result := jets Z obs (a/r^p) b positive hb input (purchased_input_subset right obs)
    have firstPrice : (early:ℝ)*δ^(-3/2:ℝ)*(a/r^p) = fee₁/r^p :=
      (mul_div_assoc _ _ _).symm
    rw [← firstPrice]
    exact ⟨result.1,result.2.1⟩
  · intro annular
    obtain ⟨positive,input⟩ := purchased_letter_input (rows:=B) (p:=p) (fee:=b)
      right.2.2.1 marked hr hb le_rfl annular
    have result := jets Z obs a (b/r^p) ha positive (purchased_input_subset left obs) input
    have lastPrice : (late:ℝ)*δ^(-3/2:ℝ)*(b/r^p) = fee₂/r^p :=
      (mul_div_assoc _ _ _).symm
    rw [← lastPrice]
    exact result.2.2


/-- Assemble the prefix and the two ordered remainder products on the
original solving domain. The same formula applies to ordinary sources
with divisor one and to every measured annulus. The scalar weight is
never multiplied into a differentiable field. -/
theorem purchased_mask_band_jets {Ω O Z : Set X} {mask : X → ℝ}
    {N J₀ : ℕ} {ell : Pos} {raw early cross rest : Rows} {l : κ} {r : ℝ} {p : ℕ}
    {word : κ →₀ ℤ} {u v w : ℝ}
    (op : IsOpen O) (inside : Z ⊆ Ω) (cover : Ω ∩ tsupport mask ⊆ O)
    (split : raw = early + (cross+rest) ∧
      (∀ y, mask y = 0 → early.1 y = 0 ∧ early.2 y = 0 ∧
        (cross+rest).1 y = 0 ∧ (cross+rest).2 y = 0)) :
    let Z₀ := Z ∩ tsupport mask
    let weight := purchasedLetterDivisor l r p word
    let tail := cross+rest
    (ForcingJet N ell O Z₀ early.1 (u/weight) ∧ ForcingJet N ell O Z₀ early.2 (u/weight)) →
    (ForcingJet J₀ ell O Z₀ cross.1 (v/weight) ∧ ForcingJet J₀ ell O Z₀ cross.2 (v/weight)) →
    (ForcingJet J₀ ell O Z₀ rest.1 (w/weight) ∧ ForcingJet J₀ ell O Z₀ rest.2 (w/weight)) →
    (∀ z ∈ Ω, raw.1 z = early.1 z+tail.1 z ∧ raw.2 z = early.2 z+tail.2 z) ∧
    (∀ a ≥ u, ForcingJet N ell Ω Z early.1 (a/weight) ∧ ForcingJet N ell Ω Z early.2 (a/weight)) ∧
    (∀ b ≥ v+w, ForcingJet J₀ ell Ω Z tail.1 (b/weight) ∧ ForcingJet J₀ ell Ω Z tail.2 (b/weight)) := by
  intro Z₀ weight tail main fst snd
  have sub : Z₀ ⊆ O := fun _ hz => cover ⟨inside hz.1,hz.2⟩
  have nn : 0 ≤ weight := zero_le_one.trans (purchased_letter_divisor_one l r p word)
  refine ⟨?_,?_,?_⟩
  · intro z _
    rw [split.1]
    exact ⟨rfl,rfl⟩
  · intro a enough
    have paid := div_le_div_of_nonneg_right enough nn
    exact ⟨purchased_mask_jet op cover (fun y hy => (split.2 y hy).1) (main.1.increase paid),
      purchased_mask_jet op cover (fun y hy => (split.2 y hy).2.1) (main.2.increase paid)⟩
  intro b enough
  have paid : v/weight+w/weight ≤ b/weight := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right enough nn
  have re : ForcingJet J₀ ell O Z₀ tail.1 (b/weight) :=
    (ForcingJet.add op sub fst.1 snd.1).increase paid
  have im : ForcingJet J₀ ell O Z₀ tail.2 (b/weight) :=
    (ForcingJet.add op sub fst.2 snd.2).increase paid
  exact ⟨purchased_mask_jet op cover (fun y hy => (split.2 y hy).2.2.1) re,
    purchased_mask_jet op cover (fun y hy => (split.2 y hy).2.2.2) im⟩

#print axioms purchased_mask_band_jets

#print axioms purchased_mask_jet
#print axioms purchased_reseed_blank
#print axioms purchased_installed_rows
#print axioms purchased_retained_width
#print axioms purchased_mixed_inheritance

end CriticalEmbedding.Convergence
end
