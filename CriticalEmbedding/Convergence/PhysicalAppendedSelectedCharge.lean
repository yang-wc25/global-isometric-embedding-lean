import CriticalEmbedding.Convergence.PhysicalAppendedDoubledSource
import CriticalEmbedding.Convergence.PhysicalSelectedHistoryRectangles
import CriticalEmbedding.Convergence.PhysicalSelectedSiteSlot

/-! The secondary packet is the actual measured selection, with the
gain inserted into the bill exactly once.  Its positive and negative
doubled labels have the same preselected ambient and weighted prices. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped NNReal Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister


open MeasureTheory
open scoped ComplexConjugate
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1200
set_option Elab.async false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "UnitWidth" => (⟨1,one_pos⟩ : Pos)

section Price
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ}

/-- The actual charge rectangle, not an order-zero sample. -/
def SelectedDoublePrice (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (N p : ℕ)
    (center : (CriticalEmbedding.E n)) (d : Pos) (ξ : StrongDual ℝ (CriticalEmbedding.E n)) (Ω : Set (CriticalEmbedding.E n))
    (met : (CriticalEmbedding.E n) → S ≃L[ℝ] StrongDual ℝ S) (row : (CriticalEmbedding.E n) → S →L[ℝ] E q)
    (mass ambient full gain : ℝ) (H₁ : (E n → StrongDual ℝ S) × (E n → StrongDual ℝ S)) : Prop :=
  let P := fun z ↦ metricKernelProjection (met z) (row z)
  let R := (row center).ker
  let Full := fun (H : (CriticalEmbedding.E n) → StrongDual ℝ S) ↦
    ∀ r : (CriticalEmbedding.E n) → StrongDual ℝ R, (∀ y : (CriticalEmbedding.E n), ∀ s : R, let x := center+(d:ℝ) • y
      r y s = H x (P x s)/2) →
    ∀ a ≤ p, ∀ l ≤ N, ∀ y : (CriticalEmbedding.E n),
      ‖y‖^a * ‖iteratedFDeriv ℝ l r y‖ ≤ full*mass
  (∀ B ⊆ Ω, ForcingJet N d Ω B H₁.1 (ambient*mass) ∧ ForcingJet N d Ω B H₁.2 (ambient*mass)) ∧
  Full H₁.1 ∧ Full H₁.2 ∧
    ∀ s ∈ R, (∀ β, mixedStressCovector j ξ β s = 0) →
    ∀ g : (CriticalEmbedding.E n) → ℂ, (∀ y : (CriticalEmbedding.E n), let x := center+(d:ℝ) • y
      g y = ((H₁.1 x (P x s):ℂ)+Complex.I*(H₁.2 x (P x s):ℂ))/2) →
    ∀ a ≤ p, ∀ l ≤ N, ∀ y : (CriticalEmbedding.E n),
    ‖y‖^a * ‖iteratedFDeriv ℝ l g y‖ ≤ gain*mass*‖s‖*(d:ℝ)

theorem selected_double_conjugate (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (N p : ℕ)
    (center : (CriticalEmbedding.E n)) (d : Pos) (ξ : StrongDual ℝ (CriticalEmbedding.E n)) (Ω : Set (CriticalEmbedding.E n))
    (met : (CriticalEmbedding.E n) → S ≃L[ℝ] StrongDual ℝ S) (row : (CriticalEmbedding.E n) → S →L[ℝ] E q)
    (mass ambient full gain : ℝ)
    (H₁ : (E n → StrongDual ℝ S) × (E n → StrongDual ℝ S)) (op : IsOpen Ω)
    (paid : SelectedDoublePrice j N p center d ξ Ω met row mass ambient full gain H₁) :
    SelectedDoublePrice j N p center d ξ Ω met row mass ambient full gain (H₁.1,-H₁.2) := by
  refine ⟨fun B sub => ⟨(paid.1 B sub).1,ForcingJet.neg op sub (paid.1 B sub).2⟩,
    paid.2.1,?_,?_⟩
  · intro r hr a ha l hl y
    have bound := paid.2.2.1 (-r) (by
      intro t s
      specialize hr t s
      simp only [Pi.neg_apply,ContinuousLinearMap.neg_apply] at hr ⊢
      rw [hr,neg_div,neg_neg]) a ha l hl y
    simpa only [iteratedFDeriv_neg_apply,norm_neg] using bound
  · intro s hs miss g hg a ha l hl y
    have bound := paid.2.2.2 s hs miss (Complex.conjLIE ∘ g) (by
      intro t
      rw [Function.comp_apply,Complex.conjLIE_apply,hg]
      have two : conj (2:ℂ) = 2 := by
        rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]
      have flip (u v : ℝ) : conj (((u:ℂ)+Complex.I*((-v:ℝ):ℂ))/2) =
          ((u:ℂ)+Complex.I*(v:ℂ))/2 := by
        simp [map_div₀,two] <;> ring
      let z := center + (d:ℝ) • t
      let r := metricKernelProjection (met z) (row z) s
      exact flip (H₁.1 z r) (H₁.2 z r)) a ha l hl y
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left g y l] at bound
    exact bound
#print axioms selected_double_conjugate
end Price

private theorem relayed_twice {L M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold 𝓘(ℝ,X) ∞ M] (site : MixedPhysicalSite Key L n M) :
    relayed (relayed site) = site := by
  have one : (fun o => ((site.phase o ∘ Sum.swap) ∘ Sum.swap)) = site.phase := by
    funext o k; cases k <;> rfl
  have two : (fun o => ((site.wavelength o ∘ Sum.swap) ∘ Sum.swap)) = site.wavelength := by
    funext o k; cases k <;> rfl
  change {site with
    phase := fun o => ((site.phase o ∘ Sum.swap) ∘ Sum.swap)
    wavelength := fun o => ((site.wavelength o ∘ Sum.swap) ∘ Sum.swap)} = site
  rw [one,two] <;> rfl

/-- The old alphabet remains untouched. For every actual selected slot,
including a zero-weight or deleted center, the two signed input rows are
paid using exactly the joint gain of that slot and one common price.
The slot is *not* required to have an old quadratic provenance. -/
theorem appended_slot_rectangles {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N p : ℕ) (B : ℝ≥0) (γ value μ A : ℝ) (pos : 0 < γ) :
    ∃ ambient full gain : ℝ, 0 ≤ ambient ∧ 0 ≤ full ∧ 0 ≤ gain ∧
      ∀ {M L F : Type*} {q : ℕ} [Fintype L] [TopologicalSpace M]
        [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M] [T2Space M]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {base : MixedPhysicalSite Key L n M}
        {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
        {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
        (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
        (Z : ∀ i : I₁, Fin (points i) → angle i → FixedGaussianMaterial base)
        (jac α : ∀ i, Fin (points i) → ℝ) (power : ℝ)
        (bill : ∀ i, Fin (points i) → angle i → ℝ)
        (hj : ∀ i t, 0 ≤ jac i t) (hp : 0 ≤ power) (hi : ∀ i t θ, 0 ≤ bill i t θ)
        (width : ℝ) (φ : Key → M → ℝ) (wave : Key → ℝ)
        (U V Z₀ C : MixedPhysicalWeight Key n M)
        (first : ∀ i k, U.label i (.inr k) = 0)
        (second : ∀ i k, V.label i (.inr k) = 0)
        (third : ∀ i k, Z₀.label i (.inr k) = 0)
        («D» : MixedIntegerWord Key L S F n q) (w : Pos) (Ω buffer : Set X)
        (op : IsOpen Ω) (inside : buffer ⊆ Ω) (cvx : Convex ℝ buffer)
        (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
        (mask : X → ℝ),
      let cost := fun i t θ => power*bill i t θ
      let pack := selectedSiteRegister atoms Z jac α cost width
      let site₀ := base.withMaterialPhases (selectedSitePhases atoms Z α (φ ∘ Sum.swap))
        (selectedSiteWaves atoms width (wave ∘ Sum.swap))
      let site := relayed site₀
      let W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := secondary pack
      let actual := «D».withFoldedSource j site U (V.appendModes W) (Z₀.appendModes C) 2 mask
      site.uses C (site.forcing U W U 1) →
      (∀ o k, site.phase o (.inl k) = (base.withMaterialPhases φ wave).phase o (.inl k) ∧
        site.wavelength o (.inl k) = wave (.inl k)) ∧
      ∀ (slot : Fin pack.weight.count),
      let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm slot
      let i := node.1.1
      let t := node.1.2
      let «Q» := atoms i t
      let a := node.2.2
      let T := Z i t («Q».point a)
      let d := T.width
      let mass := «Q».weight a * (jac i t * ((α i t)^2 * cost i t («Q».point a)))
      let P : X → S →L[ℝ] S := fun z ↦ metricKernelProjection (met z) (row z)
      let m : Key →₀ ℤ := Finsupp.single (.inr slot.val) 2
      («D».label = m ∨ «D».label = -m) →
      «D».source = (selectedSiteMaterial atoms Z α slot).source →
      width = ((selectedSiteMaterial atoms Z α slot).width:ℝ) →
      (∀ θ y,
        ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • (Z i t θ).realShape z)
          ((B:ℝ)*Real.exp (-γ*‖y‖^2)) ∧
        ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • (Z i t θ).imagShape z)
          ((B:ℝ)*Real.exp (-γ*‖y‖^2))) →
      T.center ∈ buffer → (d:ℝ) ≤ w → (w:ℝ) ≤ 1 → ‖T.frequency‖ ≤ value →
      Ω ⊆ (site.chart «D».source).target →
      ForcingJet N d Ω (tsupport mask) mask μ → tsupport mask ⊆ buffer →
      ContDiffOn ℝ ∞ P Ω → ForcingJet N w Ω buffer (fderiv ℝ P) A →
      SelectedDoublePrice j N p T.center d T.frequency Ω met row mass ambient full gain actual.forcing := by
  obtain ⟨ambient,ah,bare⟩ := selected_history_ambient j N B γ value μ pos
  obtain ⟨full,gain,fh,gh,charge⟩ := selected_history_rectangles j N p B γ value μ A pos
  refine ⟨ambient,full,gain,ah,fh,gh,?_⟩
  intro M L F q _ _ _ _ _ _ _ base I₁ _ angle _ law₁ points atoms Z jac α power bill hj hp hi
    width φ wave U V Z₀ C first second third «D» w Ω buffer op inside cvx met row mask
    cost pack site₀ site W actual uses
  refine ⟨fun _ _ => ⟨rfl,rfl⟩,?_⟩
  intro slot node i t «Q» a T d mass P m orient owner clock supply start dw ws freq target
    mprice body hP jet
  have match₀ := selected_slot_interface atoms Z jac α cost width (φ ∘ Sum.swap) (wave ∘ Sum.swap)
    slot «D».source owner clock
  have named (l : Fin pack.weight.count) : pack.label l = Finsupp.single (.inl l.val) 1 := rfl
  let word := relayedWord «D» slot.val 2
  let normal := word.withFoldedSource j site₀ pack pack pack 0 mask
  have bought : SelectedDoublePrice j N p T.center d T.frequency Ω met row mass ambient full gain
      normal.forcing := by
    have pp : ∀ θ, 0 ≤ cost i t θ := fun θ => mul_nonneg hp (hi i t θ)
    have pw : ∀ k, 0 ≤ «Q».weight k := fun k => («Q».positive k).le
    exact ⟨bare (Z i t) supply (jac i t) (α i t) (cost i t) «Q».point «Q».weight
      (hj i t) pp pw a site₀ pack named slot word rfl Ω op mask (dw.trans ws) freq target
      match₀.1 match₀.2.2.2 mprice (body.trans inside) match₀.2.1 match₀.2.2.1,
      charge (Z i t) supply (jac i t) (α i t) (cost i t) «Q».point «Q».weight
        (hj i t) pp pw a site₀ pack named slot word rfl w Ω buffer op inside cvx met row mask
        start dw ws freq target match₀.1 match₀.2.2.2 mprice body match₀.2.1 match₀.2.2.1 hP jet⟩
  have both := appended_sources site U V Z₀ pack C first second third named uses slot j
    «D».source (site.chart «D».source) mask
  have swap : relayed site = site₀ := relayed_twice site₀
  rw [swap] at both
  rcases orient with up|down
  · have same : actual.forcing = normal.forcing := by
      dsimp only [actual,MixedIntegerWord.withFoldedSource]
      rw [up]
      exact both.1
    rw [same]
    exact bought
  · have same : actual.forcing = (normal.forcing.1,-normal.forcing.2) := by
      dsimp only [actual,MixedIntegerWord.withFoldedSource]
      rw [down]
      exact both.2.2
    rw [same]
    exact selected_double_conjugate j N p T.center d T.frequency Ω met row mass ambient full gain
      normal.forcing op bought
#print axioms appended_slot_rectangles
section SignedReturn
variable {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
open scoped InnerProductSpace
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => E (criticalDim n)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

private theorem conjugate_jet {g : ℕ} {d : Pos} {Ω Z : Set X} {f : X → ℂ} {fee : ℝ}
    (paid : ForcingJet g d Ω Z f fee) :
    ForcingJet g d Ω Z (fun x => conj (f x)) fee := by
  change ForcingJet g d Ω Z (Complex.conjLIE ∘ f) fee
  let op := Complex.conjCLE.toContinuousLinearMap
  refine ⟨op.contDiff.comp_contDiffOn paid.smooth,op.contDiff.comp_contDiffOn paid.budget.1,
    paid.budget.2.1,?_⟩
  intro l hl x hx
  rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left f x l]
  exact paid.budget.2.2 l hl x hx


private theorem strain_flip (σ : ℝ) (F f : M → Y) (smooth : ContMDiff IM IY ∞ f)
    (e : OpenPartialHomeomorph M X) (u v z : X) :
    quarticPacketComponent e u v (linearStrain (I:=IM) σ F (-f)) z =
    -quarticPacketComponent e u v (linearStrain (I:=IM) σ F f) z := by
  let x := e.symm z
  let a := inverseChartTangent e z u
  let b := inverseChartTangent e z v
  have vel : actualVelocity (I:=IM) (-f) x = (-1:ℝ) • actualVelocity (I:=IM) f x := by
    have scale : actualVelocity (I:=IM) (fun y => (-1:ℝ) • f y) x =
        (-1:ℝ) • actualVelocity (I:=IM) f x := const_smul_mfderiv (smooth.mdifferentiable (by simp) x) (-1:ℝ)
    have same : (fun y => (-1:ℝ) • f y) = -f := by funext y; simp
    rw [same] at scale
    exact scale
  let dF := actualVelocity (I:=IM) F x
  let df := actualVelocity (I:=IM) f x
  change σ⁻¹ * (inner ℝ (dF a) (actualVelocity (I:=IM) (-f) x b) +
    inner ℝ (actualVelocity (I:=IM) (-f) x a) (dF b)) =
      -(σ⁻¹ * (inner ℝ (dF a) (df b) + inner ℝ (df a) (dF b)))
  rw [vel]
  simp only [df,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Invoke the positive solve once. Conjugate the signed displacement,
the true raw principal, its carrier and both independently priced jets. -/
theorem selected_strain_flip {S F : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (U V Z₀ : Weight)
    («D» : MixedIntegerWord Key L S F n q) (mask : X → ℝ)
    (out : QuarticModeField n M) (smooth : ContMDiff IM IY ∞ out.imagField)
    (g : ℕ) (d : Pos) (U₀ Ω S₀ : Set X)
    (residual : X → S → ℂ) (f₀ : S → ℝ) (A₀ : ℝ) :
    let e := site.chart «D».source
    let carrier := fun l => materialIntegerPhase l (site.phase «D».source) (site.wavelength «D».source)
    let raw := «D».withFoldedSource j site U V Z₀ 2 mask
    let flip := {«D» with label := -«D».label}
    let rev := flip.withFoldedSource j site U V Z₀ 2 mask
    let read₀ := fun (x u v : X) (f : M → Y) =>
      quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference f) x
    let wave₀ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    (∀ x ∈ S₀, ∀ u v, let w₀ := j.symm (symmetricSquareProduct X u v)
      (read₀ x u v out.realField : ℂ)+Complex.I*(read₀ x u v out.imagField : ℂ) -
        carrier «D».label x*((raw.forcing.1 x w₀ : ℂ)+Complex.I*(raw.forcing.2 x w₀ : ℂ)) =
        2*carrier «D».label x*residual x w₀) →
    (∀ s, ForcingJet g d U₀ S₀ (fun x => residual x s) (f₀ s)) →
    ForcingJet (g+2) wave₀ Ω S₀ (carrier «D».label) A₀ →
    (∀ x ∈ S₀, ∀ u v, let w₀ := j.symm (symmetricSquareProduct X u v)
      (read₀ x u v out.registered_neg_imag.realField : ℂ)+Complex.I*(read₀ x u v out.registered_neg_imag.imagField : ℂ) -
        carrier flip.label x*((rev.forcing.1 x w₀ : ℂ)+Complex.I*(rev.forcing.2 x w₀ : ℂ)) =
        2*carrier flip.label x*conj (residual x w₀)) ∧
    (∀ s, ForcingJet g d U₀ S₀ (fun x => conj (residual x s)) (f₀ s)) ∧
      ForcingJet (g+2) wave₀ Ω S₀ (carrier flip.label) A₀ := by
  intro e carrier raw flip rev read₀ wave₀ correct slow fast
  let k := fun B : Weight => B.carriers (site.phase «D».source) (site.wavelength «D».source)
  have swapped : rev.forcing = (raw.forcing.1,-raw.forcing.2) :=
    quarticFoldedSourceRows_neg j (k U) (k V) (k Z₀) e e «D».label 2 mask
  have ph (x) : carrier flip.label x = conj (carrier «D».label x) := by
    simpa only [zero_sub,materialIntegerPhase_zero,mul_one] using
      materialIntegerPhase_sub «D».label 0 (site.phase «D».source) (site.wavelength «D».source) x
  refine ⟨?_,fun s => conjugate_jet (slow s),?_⟩
  · intro x hx u v w₀
    have neg : read₀ x u v out.registered_neg_imag.imagField = -read₀ x u v out.imagField :=
      strain_flip site.σ site.reference out.imagField smooth e u v x
    have pos : read₀ x u v out.registered_neg_imag.realField = read₀ x u v out.realField := rfl
    have eq := congrArg (fun t : ℂ => conj t) (correct x hx u v)
    have two : conj (2:ℂ) = 2 := by
      rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]
    rw [swapped,ph,neg,pos]
    simp only [map_sub,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,two,
      Pi.neg_apply,ContinuousLinearMap.neg_apply,Complex.ofReal_neg,neg_mul,mul_neg] at eq ⊢
    exact eq
  · have same : carrier flip.label = fun x => conj (carrier «D».label x) := funext ph
    rw [same]
    exact conjugate_jet fast
#print axioms selected_strain_flip
end SignedReturn

/-- The new outgoing wavelength is not the old sampling width.  It is
legitimate to read at δ only with the displayed high-order loss. -/
theorem selected_secondary_width {a : ℝ} (ap : 0 < a) (a₁ : a ≤ 1)
    {β : ℝ} (bp : 0 ≤ β) (stage g : ℕ) :
    let e := blockExponent stage
    let σ := fourthExitSlope stage
    let δ := a^(e+2*β)
    let d := Real.sqrt (a^(e+2*σ))
    (max 1 (δ/d^2)) ^ g ≤ a^(-2*(g:ℝ)*σ) := by
  intro e σ δ d
  have slope : 0 < σ := (fourthExitSlope_spec stage).1
  have clock : d^2 = a^(e+2*σ) := Real.sq_sqrt (Real.rpow_nonneg ap.le _)
  have rise : max 1 (δ/d^2) ≤ a^(-2*σ) := by
    apply max_le
    · rw [← Real.rpow_zero a]
      exact Real.rpow_le_rpow_of_exponent_ge ap a₁ (by linarith)
    · dsimp only [δ]
      rw [clock,← Real.rpow_sub ap]
      exact Real.rpow_le_rpow_of_exponent_ge ap a₁ (by linarith)
  refine (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) rise g).trans_eq ?_
  rw [← Real.rpow_natCast (a^(-2*σ)) g,← Real.rpow_mul ap.le]
  congr 1
  ring
#print axioms selected_secondary_width

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff

/-- The exit width changes only the observer. The material amplitude is
still the one at which the first two corrections were bought. -/
def MixedPhysicalSite.fourthExit {n : ℕ} {κ «ι» M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (site : MixedPhysicalSite κ «ι» n M)
    (stage : ℕ) : MixedPhysicalSite κ «ι» n M :=
  { site with
    exponent := blockExponent stage + 2*fourthExitSlope stage
    exponent_nonneg := by linarith only [blockExponent_pos stage,(fourthExitSlope_spec stage).1]
    exponent_small := by linarith only [blockExponent_le stage,(fourthExitSlope_spec stage).2] }


open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

private theorem fourth_weight_width {x y fee : ℝ} (hx : 0 ≤ x) (xy : x ≤ y)
    (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (buy : y^k*a ≤ fee) : x^k*a ≤ fee :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx xy k) ha).trans buy

private theorem fourth_weight_degree {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) (k : ℕ) :
    y^(-3*(k:ℝ)/2) ≤ x^(-3*(k:ℝ)/2) := by
  rw [neg_mul,neg_div,Real.rpow_neg hx.le,Real.rpow_neg (hx.le.trans xy)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le xy (by positivity))

section
variable {M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => TensorSection (I:=IM) (M:=M)
/-- Keep every actual carrier, changing only the price of the derivative
width. This can be done separately for each of the old paid stages. -/
def QuarticWeightPrices.atNarrowerWidth {i : Fin 4} {H : Tensor} {W : QuarticWeight n M}
    {F : M → Y} {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {t σ h x y K L : ℝ} (P : QuarticWeightPrices i H W F e z m t σ h y K L)
    (hp : 0 < h) (xp : 0 < x) (xy : x ≤ y) (kn : 0 ≤ K) :
    QuarticWeightPrices i H W F e z m t σ h x K L := by
  have narrow {f : M → Y} {B : ℝ} (old : NativePacketBound e z (m+2) y f B) :
      NativePacketBound e z (m+2) x f B :=
    ⟨old.1,fun k hk ↦ fourth_weight_width xp.le xy k (norm_nonneg _) (old.2 k hk)⟩
  refine ⟨P.meanPrice,P.packetPrice,P.errorPrice,narrow P.mean,fun i ↦ narrow (P.packet i),
    P.degree.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (fourth_weight_degree xp xy i.val) (Real.rpow_nonneg hp.le _)) kn),P.error,?_⟩
  intro k hk a b
  obtain ⟨q⟩ := P.slot k hk a b
  exact ⟨⟨q.window,q.isOpen,q.mem,q.carrier,q.principal,q.transport,q.nonzero,q.demodulated,
    q.meanFee,q.transportFee,q.meanRegular,q.transportRegular,
    fourth_weight_width xp.le xy k (norm_nonneg _) q.meanBound,
    fun j ↦ fourth_weight_width xp.le xy k (norm_nonneg _) (q.transportBound j),q.total⟩⟩
end

end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open scoped ContDiff Topology BigOperators NNReal Classical
set_option maxHeartbeats 2800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

/-- The outgoing site changes only the observer. Its clock is the actual
square of the fresh primary width, even after re-applying fourthExit. -/
theorem selected_exit_width (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (width : site.exponent = blockExponent stage + 2*par.β) (g : ℕ) :
    let base := site.fourthExit stage
    let d := Real.sqrt (site.amplitude^(blockExponent stage + 2*fourthExitSlope stage))
    base.fourthExit stage = base ∧ base.δ = d^2 ∧ base.δ ≤ site.δ ∧
      (max 1 (base.δ/d^2))^g = 1 := by
  intro base d
  have exactWidth : base.δ = d^2 := (Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)).symm
  have hp : 0 < base.δ := Real.rpow_pos_of_pos site.positive _
  refine ⟨rfl,exactWidth,?_,?_⟩
  · change site.amplitude ^ (blockExponent stage + 2*fourthExitSlope stage) ≤ site.amplitude^site.exponent
    rw [width]
    exact fourthExitSlope_width par site.positive site.small
  · rw [←exactWidth,div_self hp.ne',max_self,one_pow]

/-- Exactly the last continuation of the registered terminal solve, once
its mode lists have been chosen. W and C are bought on the fine square;
only U,V,Z are repriced, on unchanged fields and unchanged supports. -/
theorem selected_exit_receiver (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (width : site.exponent = blockExponent stage + 2*par.β)
    (m : ℕ) (U V Z W C Y₄ : Weight) :
    let baseSite := site.fourthExit stage
    let base := baseSite.fourthExit stage
    let d := Real.sqrt (site.amplitude^(blockExponent stage + 2*fourthExitSlope stage))
    let V' := V.appendModes W
    let Z' := Z.appendModes C
    (∀ (block : TransferBlock) (K : ℝ), 5 ≤ K →
    (4*K ≤ block.velocityPrice ∧ 4*K + 2^m*(10*K^2) ≤ block.comparisonPrice) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 0 0 U.weight
      baseSite.reference (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ
        baseSite.amplitude baseSite.δ 1 1)) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 1
      (quarticSecondForcing baseSite.demand U.weight) V.weight baseSite.reference
      (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude baseSite.δ 5 5)) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight V.weight) Z.weight baseSite.reference
      (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude baseSite.δ 5 5)) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      baseSite.reference (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ
        baseSite.amplitude base.δ (K-5) (K-5))) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight W.weight) C.weight baseSite.reference
      (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude base.δ (K-5) (K-5))) →
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,V'.weight,Z'.weight,Y₄.weight]
    ∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
      baseSite.demand baseSite.reference (baseSite.chart b) z block m (Real.sqrt baseSite.amplitude)
      baseSite.σ baseSite.amplitude base.δ)) →
    ∀ (block : TransferBlock) (K : ℝ), 5 ≤ K →
    (4*K ≤ block.velocityPrice ∧ 4*K + 2^m*(10*K^2) ≤ block.comparisonPrice) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 U.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ
        site.amplitude site.δ 1 1)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 1
      (quarticSecondForcing site.demand U.weight) V.weight site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight V.weight) Z.weight site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ
        site.amplitude (d^2) (K-5) (K-5))) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight W.weight) C.weight site.reference
      (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude (d^2) (K-5) (K-5))) →
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,V'.weight,Z'.weight,Y₄.weight]
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
      site.demand site.reference (site.chart b) z block m (Real.sqrt site.amplitude)
      site.σ site.amplitude (d^2)) := by
  intro baseSite base d V' Z' read₀ block K enough budget p₁ p₂ p₃ pW pC
  have clocks := selected_exit_width site par width m
  have fit : baseSite.δ ≤ site.δ := clocks.2.2.1
  have hp : 0 < baseSite.δ := Real.rpow_pos_of_pos site.positive _
  have same : base.δ = d^2 := clocks.2.1
  rw [←same] at pW pC ⊢
  exact read₀ block K enough budget
    (fun b x hx ↦ ⟨(p₁ b x hx).some.atNarrowerWidth site.positive hp fit (by norm_num)⟩)
    (fun b x hx ↦ ⟨(p₂ b x hx).some.atNarrowerWidth site.positive hp fit (by norm_num)⟩)
    (fun b x hx ↦ ⟨(p₃ b x hx).some.atNarrowerWidth site.positive hp fit (by norm_num)⟩)
    pW pC

#print axioms selected_exit_width
#print axioms selected_exit_receiver

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
