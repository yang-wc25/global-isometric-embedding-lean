import CriticalEmbedding.Feedback.FourthSheetGap
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology MatrixOrder ComplexOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n m : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] 
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "N₀" => CriticalEmbedding.E k
open MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P04
open Metric
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 4500000

/-- This price is independent of the chosen carrier and sheet size, not
only of the room. A finite arity menu may have different coordinate spaces,
and repeated sheets in that menu retain their own mark maps. -/
theorem measured_arity_supply
    {I : Type*} [Fintype I] {V : I → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (Ω : Set Z) (K : I → Set Z) (opΩ : IsOpen Ω) (ck : ∀ i, IsCompact (K i)) (sub : ∀ i, K i ⊆ Ω)
    (hH : ∀ i l, ContDiffOn ℝ ∞ (fun z => H z i l) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : ∀ f∈fs, SmoothColumnOn Ω f)
    («D» m : ℕ) (A B : ℝ) (R : I → ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (rn : ∀ i, 0 ≤ R i) 
    (P Q : ∀ i, Set (V i)) (pc : ∀ i, IsCompact (P i)) (qo : ∀ i, IsOpen (Q i))
    (pq : ∀ i, P i ⊆ Q i) :
    ∃ c > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ w : Pos₀, (w:ℝ) ≤ 1 →
    ∀ (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀)
      (strength : X₀ → N₀ →L[ℝ] N₀) (O : Set X₀), IsOpen O →
      PhysicalShapeRowSource μ α G frame strength O →
      (∀ x∈O, Function.Injective (fderiv ℝ G x)) →
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      (∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) →
      (∀ a : A₀, ForcingJet (m+1) w O O (fun x => nativeAmbientRows basis j μ G frame strength x a) A ∧
        ∀ i : I₀, ForcingJet (m+1) w O O ((w:ℝ)^2 • freshQuadraticRow basis j μ G frame strength a i) B) →
    ∀ i (ψ : X₀ × V i → Z) (o : X₀) (r : ℝ), (w:ℝ) ≤ r →
    let U := ball o r ×ˢ ((fun u : V i => (w:ℝ)⁻¹ • u) ⁻¹' Q i)
    MapsTo ψ U (K i) → ContDiffOn ℝ ∞ ψ U → WeightedJetBound (m+1) w U ψ (R i) →
    ∀ a l : I₀,
      let E₀ := ratioReceiverEnergy basis j μ G frame strength (H ∘ ψ) (ξ ∘ ψ)
        (fs.map (fun f => f ∘ ψ)) (fun _ => (w:ℝ)) (fun _ => 1) «D» a l
      ∃ E : (((ℝ × (X₀ × V i)) × X₀) × X₀) → ℝ,
        (∀ z : X₀ × V i, z.1 ∈ closedBall o (3*r/4) → (w:ℝ)⁻¹ • z.2 ∈ P i →
          ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀) ∧
        (∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : X₀ × V i, ∀ Y : X₀, ContDiffAt ℝ ∞ E (((h,p),x),Y)) ∧
        (∀ x ∈ O, ∀ p : X₀ × V i, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : X₀ × V i, ∀ Y : X₀, ∀ q ≤ m,
          ‖iteratedFDeriv ℝ q (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤
            fee * Real.exp (-c*‖Y‖^2)) := by
  rcases isEmpty_or_nonempty I with empty | full
  · refine ⟨1,one_pos,0,le_rfl,?_⟩
    intro w w1 μ α G frame strength O op phys inj sfr sst normal raw i
    exact (empty.false i).elim
  choose χ sχ χrange c cp cost cp' buy using fun i : I ↦
    fresh_center_swept (k:=k) basis j H ξ fs Ω (K i) opΩ (ck i) (sub i) hH symm positive hξ sf
      «D» m A B (R i) an bn (rn i) (P i) (Q i) (pc i) (qo i) (pq i)
  obtain ⟨bot,_,minim⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  obtain ⟨top,_,maxim⟩ := Finset.exists_max_image Finset.univ cost Finset.univ_nonempty
  refine ⟨c bot,cp bot,cost top,cp' top,?_⟩
  intro w w1 μ α G frame strength O op phys inj sfr sst normal raw i ψ o r wl U place sm jet a l E₀
  let weight := fun p : X₀ × V i ↦ χ i (r⁻¹ • (p.1-o),(w:ℝ)⁻¹ • p.2)
  let E := ratioReceiverEnergy basis j μ G frame strength (H ∘ ψ) (ξ ∘ ψ)
    (fs.map (fun f => f ∘ ψ)) (fun _ => (w:ℝ)) weight «D» a l
  obtain ⟨core,reg,joint⟩ := buy i w w1 μ α G frame strength O op phys inj sfr sst normal raw
    ψ o r w wl le_rfl place sm jet a l
  refine ⟨E,core,reg,?_⟩
  intro x hx p h hh v Y q hq
  refine (joint x hx p h hh v Y q hq).trans ?_
  exact mul_le_mul (maxim i (Finset.mem_univ i))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (minim i (Finset.mem_univ i))) (sq_nonneg _)))
    (Real.exp_pos _).le (cp' top)


open Manifold IsManifold Installation.PolarGap Installation.FirstJetClass
open scoped Classical InnerProductSpace
local notation "IM₀" => 𝓘(ℝ,X₀)

variable {L M : Type*} [Fintype L] [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

/-- All original angular carriers, with their own address and imprint on a
single weighted law. This is a joint assignment before taking a failed site:
on an installed room the only inputs are native rows, the prepaid boards and
the two true unscaled intensity bounds. -/
theorem measured_arity_invoice
    {I : Type*} [Fintype I] {V : I → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (Ω : Set Z) (K : I → Set Z) (opΩ : IsOpen Ω) (ck : ∀ i, IsCompact (K i)) (sub : ∀ i, K i ⊆ Ω)
    (hH : ∀ i l, ContDiffOn ℝ ∞ (fun z => H z i l) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : ∀ f∈fs, SmoothColumnOn Ω f)
    («D» m : ℕ) (A B : ℝ) (R : I → ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (rn : ∀ i, 0 ≤ R i) 
    (P Q : ∀ i, Set (V i)) (pc : ∀ i, IsCompact (P i)) (qo : ∀ i, IsOpen (Q i))
    (pq : ∀ i, P i ⊆ Q i)
    (num : ℕ) :
    ∃ fee ≥ (0:ℝ), ∃ c > (0:ℝ), ∃ tariff₀ : ℝ → ℝ → ℝ, (∀ p r, 0 ≤ tariff₀ p r) ∧
    ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (idx : L),
    ∀ w : Pos₀, (w:ℝ) ≤ 1 →
    ∀ (α : ℝ) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
      (O : Set X₀), IsOpen O → O ⊆ (site.chart idx).target →
      PhysicalShapeRowSource site.σ α (site.reference ∘ ((site.chart idx).symm:X₀→M)) frame strength O →
      (∀ x∈O, Function.Injective (fderiv ℝ (site.reference ∘ ((site.chart idx).symm:X₀→M)) x)) →
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      (∀ x∈O,∀ v : N₀,frame x (strength x v)∈firstJetNormal (fderiv ℝ (site.reference ∘ ((site.chart idx).symm:X₀→M)) x)) →
      (∀ a : A₀, ForcingJet (m+2) w O O
        (fun x => nativeAmbientRows basis j site.slope (site.G ∘ ((site.chart idx).symm:X₀→M)) frame strength x a) A ∧
        ∀ i : I₀, ForcingJet (m+2) w O O
          ((w:ℝ)^2 • freshQuadraticRow basis j site.slope (site.G ∘ ((site.chart idx).symm:X₀→M)) frame strength a i) B) →
    ∀ {l : ℕ} (count : l ≤ num) (address : Fin l → I)
      {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      (ν : Measure Θ) [IsFiniteMeasure ν] (point : ∀ q, Θ → V (address q)),
      (∀ q, Continuous (point q)) →
      (∀ q θ, point q θ ∈ P (address q)) →
    ∀ (ψ : ∀ q, X₀ × V (address q) → Z) (o : X₀) (d b : ℝ), 0 < d → d ≤ w → 0 < b →
      (w:ℝ) ≤ 6*b →
      let U := fun q ↦ ball o (3*(32*b)/16) ×ˢ ((fun v : V (address q) => (w:ℝ)⁻¹ • v) ⁻¹' Q (address q))
      (∀ q, MapsTo (ψ q) (U q) (K (address q)) ∧ ContDiffOn ℝ ∞ (ψ q) (U q) ∧
        WeightedJetBound (m+2) w (U q) (ψ q) (R (address q))) →
    ∀ (a : X₀ → ℝ), tsupport a ⊆ closedBall o (4*b) → ∀ gain : ℝ, 0 < gain →
    ∀ i t : I₀,
      let E₀ := fun q ↦ ratioReceiverEnergy basis j site.σ (site.reference ∘ ((site.chart idx).symm:X₀→M)) frame strength (H ∘ ψ q) (ξ ∘ ψ q)
        (fs.map (fun f => f ∘ ψ q)) (fun _ => (w:ℝ)) (fun _ => 1) «D» i t
      let law := (volume : Measure X₀).prod ν
      let value := fun (f : Fin l → X₀ → ℝ) (h : ℝ) (q : Fin l) (x : X₀) =>
        ∫ p, freshCenterFlight (E₀ q) w w (point q) a (f q) h p x ∂law
      let u := d / (w:ℝ)
      let response := fun f x ↦ gain * ((∑ q, value f u q x) - ∑ q, value f 0 q x)
      (∀ q, ∃ (E : (((ℝ × (X₀ × V (address q))) × X₀) × X₀) → ℝ) (A' c' : ℝ),
        0 ≤ A' ∧ 0 < c' ∧
        (∀ z : X₀ × V (address q), z.1 ∈ closedBall o (3*(3*(32*b)/16)/4) →
          (w:ℝ)⁻¹ • z.2 ∈ P (address q) → ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀ q) ∧
        (∀ x∈O,∀ p:X₀ × V (address q),∀Y:X₀,ContDiffAt ℝ ∞ E ((((0:ℝ),p),x),Y)) ∧
        (∀ x∈O,∀ p:X₀ × V (address q),∀Y:X₀,‖E ((((0:ℝ),p),x),Y)‖ ≤ A'*Real.exp (-c'*‖Y‖^2)) ∧
        A' = fee ∧ c' = c ∧
        (∀ x∈O,∀ h∈Icc (0:ℝ) 1,∀ p:X₀ × V (address q),∀ Y:X₀,
          ContDiffAt ℝ ∞ E (((h,p),x),Y)) ∧
        (∀ x∈O,∀ p:X₀ × V (address q),∀ h∈Icc (0:ℝ) 1,∀ v:X₀ × V (address q),∀ Y:X₀,
          ∀ k ≤ m+1, ‖iteratedFDeriv ℝ k (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤
            fee*Real.exp (-c*‖Y‖^2))) ∧
      ∀ price mass : ℝ, 0 ≤ price → 0 ≤ mass → ν.real univ ≤ mass →
      let C := tariff₀ price mass
      ∀ s ≤ m,
        let accepts := fun f ↦ (∀ q, ContDiffOn ℝ ∞ (value f 0 q) O) ∧
          ∀ q, ForcingJet (s+1) w univ univ (fun y ↦ a y^2*f q y) price
        ∀ f, accepts f → (∀ q, ContDiffOn ℝ ∞ (value f u q) O) ∧
          ForcingJet s w O O (response f) (C*u*(2*gain)) ∧
          ∀ g, accepts g → ∀ δ ≥ 0,
            (∀ q, ForcingJet (s+1) w univ univ (fun y ↦ a y^2*(f q y-g q y)) (price*(δ/gain))) →
            ForcingJet s w O O (response f - response g) (C*u*δ) := by
  obtain ⟨c,cp,fee,fnn,supply⟩ := measured_arity_supply (k:=k)
    basis j H ξ fs Ω K opΩ ck sub hH symm positive hξ sf «D» (m+1) A B R an bn rn P Q pc qo pq
  choose tariff₀ nonneg ticket using fun p r : ℝ ↦
    uniform_original_flight (n:=n) num m c fee (max p 0) (max r 0) cp fnn
      (le_max_right _ _) (le_max_right _ _)
  refine ⟨fee,fnn,c,cp,tariff₀,nonneg,?_⟩
  intro site idx w w1 α frame strength O oo inside phys inj sfr sst normal paid l count address
    Θ mθ cθ μθ bθ ν finite point pt marked ψ o d b dp dw bp ratio U table a mask gain gp
    i t E₀ law value u response
  have raw := fun (a : A₀) => fresh_site_forcing (site:=site) (idx:=idx)
    basis j frame strength oo Subset.rfl inside normal inj a (paid a).1 (paid a).2
  have wl : (w:ℝ) ≤ 3*(32*b)/16 := by rw [show 3*(32*b)/16=6*b by ring]; exact ratio
  choose E original regular joint using fun q =>
    supply w w1 site.σ α (site.reference ∘ ((site.chart idx).symm:X₀→M)) frame strength O oo phys inj sfr sst normal raw
      (address q) (ψ q) o (3*(32*b)/16) wl (table q).1 (table q).2.1 (table q).2.2 i t
  constructor
  · intro q
    refine ⟨E q,fee,c,fnn,cp,original q,fun x hx => regular q x hx 0 ⟨le_rfl,zero_le_one⟩,
      ?_,rfl,rfl,regular q,joint q⟩
    intro x hx p Y
    simpa only [norm_iteratedFDeriv_zero,freshCenterZoom,smul_zero,add_zero] using
      joint q x hx p 0 ⟨le_rfl,zero_le_one⟩ 0 Y 0 (Nat.zero_le _)
  intro price mass pn mn below C s hs
  have current := ticket price mass
  rw [max_eq_left pn,max_eq_left mn] at current
  exact current s hs count (V:=fun q ↦ V (address q)) O oo w d b dp dw bp o
    (fun q ↦ P (address q)) ν point below pt marked a mask gain gp E E₀ original regular joint

/-- Specialization to a previously fixed signed amplitude and mass tariff. -/
theorem measured_arity_turn
    {I : Type*} [Fintype I] {V : I → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (Ω : Set Z) (K : I → Set Z) (opΩ : IsOpen Ω) (ck : ∀ i, IsCompact (K i)) (sub : ∀ i, K i ⊆ Ω)
    (hH : ∀ i l, ContDiffOn ℝ ∞ (fun z => H z i l) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : ∀ f∈fs, SmoothColumnOn Ω f)
    («D» m : ℕ) (A B : ℝ) (R : I → ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (rn : ∀ i, 0 ≤ R i) 
    (P Q : ∀ i, Set (V i)) (pc : ∀ i, IsCompact (P i)) (qo : ∀ i, IsOpen (Q i))
    (pq : ∀ i, P i ⊆ Q i)
    (num : ℕ) (price mass : ℝ) (pn : 0 ≤ price) (mn : 0 ≤ mass) :
    ∃ C ≥ (0:ℝ), ∃ fee ≥ (0:ℝ), ∃ c > (0:ℝ), ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (idx : L),
    ∀ w : Pos₀, (w:ℝ) ≤ 1 →
    ∀ (α : ℝ) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
      (O : Set X₀), IsOpen O → O ⊆ (site.chart idx).target →
      PhysicalShapeRowSource site.σ α (site.reference ∘ ((site.chart idx).symm:X₀→M)) frame strength O →
      (∀ x∈O, Function.Injective (fderiv ℝ (site.reference ∘ ((site.chart idx).symm:X₀→M)) x)) →
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      (∀ x∈O,∀ v : N₀,frame x (strength x v)∈firstJetNormal (fderiv ℝ (site.reference ∘ ((site.chart idx).symm:X₀→M)) x)) →
      (∀ a : A₀, ForcingJet (m+2) w O O
        (fun x => nativeAmbientRows basis j site.slope (site.G ∘ ((site.chart idx).symm:X₀→M)) frame strength x a) A ∧
        ∀ i : I₀, ForcingJet (m+2) w O O
          ((w:ℝ)^2 • freshQuadraticRow basis j site.slope (site.G ∘ ((site.chart idx).symm:X₀→M)) frame strength a i) B) →
    ∀ {l : ℕ} (count : l ≤ num) (address : Fin l → I)
      {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      (ν : Measure Θ) [IsFiniteMeasure ν] (point : ∀ q, Θ → V (address q)),
      ν.real univ ≤ mass → (∀ q, Continuous (point q)) →
      (∀ q θ, point q θ ∈ P (address q)) →
    ∀ (ψ : ∀ q, X₀ × V (address q) → Z) (o : X₀) (d b : ℝ), 0 < d → d ≤ w → 0 < b →
      (w:ℝ) ≤ 6*b →
      let U := fun q ↦ ball o (3*(32*b)/16) ×ˢ ((fun v : V (address q) => (w:ℝ)⁻¹ • v) ⁻¹' Q (address q))
      (∀ q, MapsTo (ψ q) (U q) (K (address q)) ∧ ContDiffOn ℝ ∞ (ψ q) (U q) ∧
        WeightedJetBound (m+2) w (U q) (ψ q) (R (address q))) →
    ∀ (a : X₀ → ℝ), tsupport a ⊆ closedBall o (4*b) → ∀ gain : ℝ, 0 < gain →
    ∀ i t : I₀,
      let E₀ := fun q ↦ ratioReceiverEnergy basis j site.σ (site.reference ∘ ((site.chart idx).symm:X₀→M)) frame strength (H ∘ ψ q) (ξ ∘ ψ q)
        (fs.map (fun f => f ∘ ψ q)) (fun _ => (w:ℝ)) (fun _ => 1) «D» i t
      let law := (volume : Measure X₀).prod ν
      let value := fun (f : Fin l → X₀ → ℝ) (h : ℝ) (q : Fin l) (x : X₀) =>
        ∫ p, freshCenterFlight (E₀ q) w w (point q) a (f q) h p x ∂law
      let u := d / (w:ℝ)
      let response := fun f x ↦ gain * ((∑ q, value f u q x) - ∑ q, value f 0 q x)
      (∀ q, ∃ (E : (((ℝ × (X₀ × V (address q))) × X₀) × X₀) → ℝ) (A' c' : ℝ),
        0 ≤ A' ∧ 0 < c' ∧
        (∀ z : X₀ × V (address q), z.1 ∈ closedBall o (3*(3*(32*b)/16)/4) →
          (w:ℝ)⁻¹ • z.2 ∈ P (address q) → ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀ q) ∧
        (∀ x∈O,∀ p:X₀ × V (address q),∀Y:X₀,ContDiffAt ℝ ∞ E ((((0:ℝ),p),x),Y)) ∧
        (∀ x∈O,∀ p:X₀ × V (address q),∀Y:X₀,‖E ((((0:ℝ),p),x),Y)‖ ≤ A'*Real.exp (-c'*‖Y‖^2)) ∧
        A' = fee ∧ c' = c ∧
        (∀ x∈O,∀ h∈Icc (0:ℝ) 1,∀ p:X₀ × V (address q),∀ Y:X₀,
          ContDiffAt ℝ ∞ E (((h,p),x),Y)) ∧
        (∀ x∈O,∀ p:X₀ × V (address q),∀ h∈Icc (0:ℝ) 1,∀ v:X₀ × V (address q),∀ Y:X₀,
          ∀ k ≤ m+1, ‖iteratedFDeriv ℝ k (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤
            fee*Real.exp (-c*‖Y‖^2))) ∧
      ∀ s ≤ m,
        let accepts := fun f ↦ (∀ q, ContDiffOn ℝ ∞ (value f 0 q) O) ∧
          ∀ q, ForcingJet (s+1) w univ univ (fun y ↦ a y^2*f q y) price
        ∀ f, accepts f → (∀ q, ContDiffOn ℝ ∞ (value f u q) O) ∧
          ForcingJet s w O O (response f) (C*u*(2*gain)) ∧
          ∀ g, accepts g → ∀ δ ≥ 0,
            (∀ q, ForcingJet (s+1) w univ univ (fun y ↦ a y^2*(f q y-g q y)) (price*(δ/gain))) →
            ForcingJet s w O O (response f - response g) (C*u*δ) := by
  obtain ⟨fee,fnn,c,cp,tariff₀,nonneg,buy⟩ := measured_arity_invoice (k:=k) (L:=L) (M:=M)
    basis j H ξ fs Ω K opΩ ck sub hH symm positive hξ sf «D» m A B R an bn rn P Q pc qo pq num
  refine ⟨tariff₀ price mass,nonneg price mass,fee,fnn,c,cp,?_⟩
  intro site idx w w1 α frame strength O oo inside phys inj sfr sst normal paid l count address
    Θ mθ cθ μθ bθ ν finite point below pt marked ψ o d b dp dw bp ratio U table a mask gain gp
    i t E₀ law value u response
  have live := buy site idx w w1 α frame strength O oo inside phys inj sfr sst normal paid count
    address ν point pt marked ψ o d b dp dw bp ratio table a mask gain gp i t
  exact ⟨live.1,live.2 price mass pn mn below⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
