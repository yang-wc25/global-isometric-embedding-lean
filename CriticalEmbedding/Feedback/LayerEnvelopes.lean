import CriticalEmbedding.Feedback.SlowSlotSupport

/-! One actual correction layer, including all slots that occupy
the point, on the price and charts of its own solve. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



variable {h : ℕ}


open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


open Installation.FirstJetClass CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open SignedPencils.P04
variable {L : Type*} [Fintype L]
set_option maxHeartbeats 3100000
set_option maxRecDepth 16000


variable {I : Type*} [Fintype I]

theorem layer_slow_envelopes
    {dim J ord L₀ : ℕ} {κ : Type*} [DecidableEq κ] {site : MixedPhysicalSite κ L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ h₀ η : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1+1 ≤ ord)
    (fits : (d₀:ℝ) ≤ mesh) (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : I → ℕ → SchwartzMap X ℂ) (a b : I → ℕ → SchwartzMap X (StrongDual ℝ X))
    (χ : I → ℕ → X → ℝ) (grade : ℕ → ℕ) (solution : Fin (L₀+1) → ℝ)
    (vals : ℕ → ℝ) (i : Fin (L₀+1)) (hi : J+1 ≤ grade i.val)
    (cut : ∀ l, ForcingJet (grade i.val+1) mesh U₀ U₀ (χ l i.val) Cχ)
    (profiles : ∀ l, ∀ k ≤ grade i.val, RegisteredProfileCosts (grade i.val) k
      (A l i.val) (B l i.val) (a l i.val) (b l i.val) (solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val)))
    (U V : I → M → Y) (count : ℕ) (gain : ℝ) (ok : |gain| ≤ 1)
    (few : ∀ x ∈ U₀, (Finset.univ.filter fun l => x ∈ tsupport (χ l i.val)).card ≤ count) :
    let ob := site.chart o
    let carrier := doubleVisitPhase d₀ c ξ
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let bill := solution i*h₀^(-η)*vals i.val
    let price := registeredFineSlowLiftPrice j dim (J+1) cG G₀ Cχ freq Bβ B₁ invoice
    0 ≤ bill →
    (∀ l, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ l i.val)
      (ordinaryReturnCovectors c d₀ β carrier (A l i.val) (B l i.val) (a l i.val) (b l i.val))
      carrier 0 0 (U l) (V l)) →
    SlowPair J d₀ c ξ U₀ ((gain • ∑ l, U l) ∘ (ob.symm : X → M))
      ((gain • ∑ l, V l) ∘ (ob.symm : X → M)) ((count:ℝ)*price*bill) := by
  intro ob carrier G str bill price bn placed
  have pn : 0 ≤ price := abs_nonneg _
  rw [mul_assoc (count:ℝ)]
  apply masked_slow_positions op c ξ (fun l => χ l i.val) count gain ok ob U V
    (mul_nonneg pn bn) _ few
  · intro l x hx missing
    exact slot_pair_off _ _ _ _ _ _ _ _ _ _ _ _ _ (placed l)
      (mem_of_superset (op.mem_nhds hx) inside) missing
  · intro l
    obtain ⟨r,s,fr,fi,rep⟩ := registered_fine_slow_fields (J:=J+1) N₁ j met c hc tensor metric
      geo op inside sample dom room order fits narrow small fit cg hg rows β ξ right hf
      (A l) (B l) (a l) (b l) (χ l) grade solution vals i hi (cut l) (profiles l)
      (U l) (V l) (placed l)
    have fee : price*(d₀:ℝ)^2*bill = (d₀:ℝ)^2*(price*bill) := by ring
    rw [show registeredFineSlowLiftPrice j dim (J+1) cG G₀ Cχ freq Bβ B₁ invoice = price from rfl] at fr fi
    change ForcingJet (J+1) d₀ U₀ U₀ r (price*(d₀:ℝ)^2*bill) at fr
    change ForcingJet (J+1) d₀ U₀ U₀ s (price*(d₀:ℝ)^2*bill) at fi
    rw [fee] at fr fi
    exact ⟨r,s,fr,fi,rep⟩

#print axioms layer_slow_envelopes

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
