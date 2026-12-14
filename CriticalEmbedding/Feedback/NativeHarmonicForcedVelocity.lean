import CriticalEmbedding.Feedback.NativeHarmonicForcedSlot
import CriticalEmbedding.Feedback.SlowSynthesis
import CriticalEmbedding.Feedback.SlowPair

/-!
# Velocity of the first forced visit

Read the two fields in the original slot of the carrier table. Replace
the character only on the occupied gate, then subtract the two slow
normal corrections before differentiating. This charges the derivative
of the carrier once for each of the two field contributions.
-/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1
open Correction.IntegerCarriers Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {r : ℝ // 0 < r}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

/-- Only the gated cut fields are differentiated. Their equality holds
as functions. For the two rotated rows pointwise equality on Ω suffices. -/
theorem RegisteredSlotRepresentatives.native_harmonic_on_gate
    {q : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {μ : ℝ} {G : X → Y} {frame : X → E q →L[ℝ] Y} {strength : X → E q →L[ℝ] E q}
    {ob : OpenPartialHomeomorph M X} {Ω : Set X} {χ : X → ℝ}
    {c : X} {d : ℝ} {β : Fin 2 → StrongDual ℝ X} {carrier : X → ℂ}
    {A B : SchwartzMap X ℂ} {a b : SchwartzMap X (StrongDual ℝ X)}
    {R I : X → StrongDual ℝ S} {U V : M → Y}
    (reps : RegisteredSlotRepresentatives j met μ G frame strength ob Ω χ
      (ordinaryReturnCovectors c d β carrier A B a b) carrier R I U V)
    (solver : X → ℂ) (same : EqOn carrier solver (tsupport χ))
    (off : ∀ x ∈ Ω, x ∉ tsupport χ → R x = 0 ∧ I x = 0) :
    RegisteredSlotRepresentatives j met μ G frame strength ob Ω χ
      (ordinaryReturnCovectors c d β solver A B a b) solver R I U V := by
  have cuts (part : X × X → X) :
      (fun x => χ x • part (ordinaryReturnCovectors c d β carrier A B a b x)) =
      (fun x => χ x • part (ordinaryReturnCovectors c d β solver A B a b x)) := by
    funext x
    by_cases live : x ∈ tsupport χ
    · simp only [ordinaryReturnCovectors, same live]
    · simp only [image_eq_zero_of_notMem_tsupport live, zero_smul]
  constructor
  · intro x hx
    refine (reps.1 hx).trans ?_
    rw [cuts Prod.fst]
    by_cases live : x ∈ tsupport χ
    · simp only [registeredSlotVector, same live]
    · obtain ⟨r,i⟩ := off x hx live
      simp only [registeredSlotVector,r,i,smul_zero]
  · intro x hx
    refine (reps.2 hx).trans ?_
    rw [cuts Prod.snd]
    by_cases live : x ∈ tsupport χ
    · simp only [registeredSlotVector, same live]
    · obtain ⟨r,i⟩ := off x hx live
      simp only [registeredSlotVector,r,i,smul_zero]

#print axioms RegisteredSlotRepresentatives.native_harmonic_on_gate

/-- The profile and the normal correction may both have a radial moment.
The same divisor survives the subtraction and the velocity reading. -/
theorem native_harmonic_forced_clock
    {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    (ob : OpenPartialHomeomorph M X) (chart : ob ∈ maximalAtlas IM ∞ M) (i : Fin W.count)
    (c : X) (d : Pos) (ξ : StrongDual ℝ X) {J p : ℕ} {freq radius profile normal : ℝ}
    (hf : ‖ξ‖ ≤ freq) (small : (d:ℝ) ≤ 1)
    {O : Set X} (op : IsOpen O) (target : O ⊆ ob.target)
    (left right re im : X → Y)
    (first : ForcingJet (J+1) d O O left ((d:ℝ)^2*(profile/radius^p)))
    (second : ForcingJet (J+1) d O O right ((d:ℝ)^2*(profile/radius^p)))
    (f : ForcingJet (J+1) d O O re (normal/radius^p))
    (g : ForcingJet (J+1) d O O im (normal/radius^p)) :
    let carrier := doubleVisitPhase d c ξ
    let factor := 1+(2:ℝ)^J*(2*freq)
    let price := (factor*profile + factor*(normal/(d:ℝ)^2))/radius^p
    EqOn (tab.phase i) carrier O →
    (∀ x ∈ O,
      W.realField i (ob.symm x) = ((carrier x).re • left x + (-(carrier x).im) • right x) -
        ((carrier x).re • re x + (-(carrier x).im) • im x) ∧
      W.imagField i (ob.symm x) = ((carrier x).im • left x + (carrier x).re • right x) -
        ((carrier x).im • re x + (carrier x).re • im x)) →
    ForcingJet J d O O (fun x => (fullIntegerVelocityOperators tab ob x (some i)).1) price ∧
      ForcingJet J d O O (fun x => (fullIntegerVelocityOperators tab ob x (some i)).2) price := by
  intro carrier factor price phase rotate
  let speed := profile/radius^p + (normal/radius^p)/(d:ℝ)^2
  have cost : (d:ℝ)^2*(profile/radius^p) + normal/radius^p = (d:ℝ)^2*speed := by
    unfold speed
    rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 d.2.ne')]
  have a := (ForcingJet.sub op Subset.rfl first f).increase cost.le
  have b := (ForcingJet.sub op Subset.rfl second g).increase cost.le
  have nn : 0 ≤ speed := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos d.2)
    rw [mul_zero]
    exact a.budget.2.1
  have priceEq : price = (1+(2:ℝ)^J*(2*freq))*speed := by
    unfold price factor speed
    ring
  have adjusted (x : X) (hx : x ∈ O) :
      W.realField i (ob.symm x) =
        (carrier x).re • (left-re) x + (-(carrier x).im) • (right-im) x ∧
      W.imagField i (ob.symm x) =
        (carrier x).im • (left-re) x + (carrier x).re • (right-im) x := by
    obtain ⟨realPart,imagPart⟩ := rotate x hx
    rw [realPart,imagPart]
    simp only [Pi.sub_apply,smul_sub]
    constructor <;> abel
  rw [priceEq]
  exact registered_fine_slow_table tab ob chart i c d ξ hf nn small op target
    (left-re) (right-im) a b phase adjusted

#print axioms native_harmonic_forced_clock

/-- The actual unweighted velocity follows from the full purchased
Schwartz profile, the two observed rows and the normal row bounds.
No field changes when replacing the character on the occupied gate. -/
theorem native_harmonic_forced_velocity
    {dim J ord L₀ : ℕ} {κ L : Type*} [Fintype L] [DecidableEq κ] {site : MixedPhysicalSite κ L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ h₀ η : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+2 ≤ ord)
    (fits : (d₀:ℝ) ≤ mesh) (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (χ : ℕ → X → ℝ) (grade : ℕ → ℕ) (solution : Fin (L₀+1) → ℝ)
    (vals : ℕ → ℝ) (i : Fin (L₀+1)) (hi : J+1 ≤ grade i.val)
    (cut : ForcingJet (grade i.val+1) mesh U₀ U₀ (χ i.val) Cχ)
    (profiles : ∀ k ≤ grade i.val, RegisteredProfileCosts (grade i.val) k
      (A i.val) (B i.val) (a i.val) (b i.val) (solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val)))
    {W : QuarticWeight n M} (tab : WeightCarrierTable W) (slot : Fin W.count)
    (chart : site.chart o ∈ maximalAtlas IM ∞ M) (target : Ω ⊆ (site.chart o).target)
    (actual : X → ℂ) (R I : X → StrongDual ℝ S) (source : ℝ)
    (realRow : ForcingJet (J+1) d₀ U₀ U₀ R source)
    (imagRow : ForcingJet (J+1) d₀ U₀ U₀ I source)
    (off : ∀ x ∈ Ω, x ∉ tsupport (χ i.val) → R x = 0 ∧ I x = 0) :
    let ob := site.chart o
    let carrier := doubleVisitPhase d₀ c ξ
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (E dim)
    let bill := solution i*h₀^(-η)*vals i.val
    let P := registeredFineSlowLiftPrice j dim (J+1) cG G₀ Cχ freq Bβ B₁ invoice
    let Q := nativeHarmonicForceFee dim (J+1) B₁ invoice
    let factor := 1+(2:ℝ)^J*(2*freq)
    let fee := factor*(P*bill) + factor*(Q*source/(d₀:ℝ)^2)
    EqOn actual carrier (tsupport (χ i.val)) → EqOn (tab.phase slot) carrier U₀ →
    RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ i.val)
      (ordinaryReturnCovectors c d₀ β actual (A i.val) (B i.val) (a i.val) (b i.val))
      actual R I (W.realField slot) (W.imagField slot) →
    ForcingJet J d₀ U₀ U₀ (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).1) fee ∧
      ForcingJet J d₀ U₀ U₀ (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).2) fee := by
  intro ob carrier G str bill P Q factor fee same phase reps
  have smooth : ContDiffOn ℝ ∞ G U₀ := fun x hx =>
    ((site.smooth _).comp x (contMDiffAt_symm_of_mem_maximalAtlas chart
      (target (inside hx)))).contDiffAt.contDiffWithinAt
  have rep := reps.native_harmonic_on_gate carrier same off
  have split := native_harmonic_forced_slot (J:=J+1) (p:=0) (d:=d₀)
    (amount:=source) (radius:=1) N₁ c hc met metric target op inside dom room
    (narrow.trans fit) ((Nat.le_succ _).trans order) rows smooth (χ i.val)
    (ordinaryReturnCovectors c d₀ β carrier (A i.val) (B i.val) (a i.val) (b i.val))
    carrier R I (by simpa only [pow_zero,div_one] using realRow)
    (by simpa only [pow_zero,div_one] using imagRow) (W.realField slot) (W.imagField slot) rep
  obtain ⟨U,V,re,im,zero,fr,fi,diff⟩ := split
  obtain ⟨left,imag,first,second,rotate⟩ :=
    registered_fine_slow_fields (J:=J+1) N₁ j met c hc tensor metric geo op inside sample
      dom room order fits narrow small fit cg hg rows β ξ right hf
      A B a b χ grade solution vals i hi cut profiles U V zero
  change ForcingJet (J+1) d₀ U₀ U₀ left (P*(d₀:ℝ)^2*bill) at first
  change ForcingJet (J+1) d₀ U₀ U₀ imag (P*(d₀:ℝ)^2*bill) at second
  have quote : P*(d₀:ℝ)^2*bill = (d₀:ℝ)^2*((P*bill)/(1:ℝ)^0) := by ring
  rw [quote] at first second
  have pay := native_harmonic_forced_clock (J:=J) (p:=0) (radius:=1)
    (profile:=P*bill) (normal:=Q*source) tab ob chart slot c d₀ ξ hf small op (inside.trans target)
    left imag re im first second fr fi phase
  have total := pay (fun x hx => by
    obtain ⟨u,v⟩ := diff x hx
    obtain ⟨a₀,b₀⟩ := rotate x hx
    rw [a₀] at u
    rw [b₀] at v
    exact ⟨u,v⟩)
  simpa only [pow_zero,div_one] using total

#print axioms native_harmonic_forced_velocity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
