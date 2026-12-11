import CriticalEmbedding.SignedPencils.P04.RegisteredInitialPulseAngle
import CriticalEmbedding.SignedPencils.P04.RegisteredSolvedHeldFirsts

/-! # Uniform prices for the actual carried funded held columns

The solved scalar at each old slot, including the pulse slot, is the
one whose square enters the primitive stress. The pulse angle of its
diagonal uses the original actual profile. The two funded master
families retain all their harmonics at the terminal scale.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Matrix Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Incidence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.SlowDebit CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Convergence CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff InnerProductSpace

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n d m k a l q t v depth rest : ℕ} {M Ord Res Reg Site Donor Copy : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
    [Fintype Reg] [Fintype Site] [Fintype Donor] [Fintype Copy]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Modes" => Fin 2 × Fin l
local notation "Width" => FiniteInstallationFamily.Scale

variable [CompactSpace M]

theorem registered_solved_carried_held_jet_budget {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (base : Recipe M m k) (g : M → Fin (m+1) → ℝ)
    (P u : M → Eu d) (height : M → Eu (m+1)) (δ₀ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ height)
    (hP : ContMDiff IM 𝓘(ℝ,Eu d) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) P x))
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) u x)) (door : ProjectionDoor (n:=n) P u)
    (wk : Fin k → M → Eu d) (hw : ∀ i x, base.weight i x≠0 → wk i x∈normalSpace (I:=IM) P x)
    (hseed : ∀ i, ContMDiff IM 𝓘(ℝ,Eu d) ∞ (fun x => base.weight i x • wk i x))
    (wt : ∀ i x, |base.weight i x|≤1)
    (unit : ∀ i x, base.weight i x≠0 → inner ℝ (wk i x) (wk i x)=1)
    (inv : Eu n → M) (K U : Set (Eu n)) (compact : IsCompact K) (inside : K⊆U)
    (op : IsOpen U) (hfoot : ContMDiffOn IM IM ∞ inv U)
    (T : TerminalFourierData Reg Res Modes (Eu n) (fun x => normalSpace (I:=IM) P (inv x)))
    (packet : FourPartData Ord Res (Fin (m+1)) Modes Site (Eu n))
    (target : Site → Fin (m+1)) (recv : Fin (m+1) → Fin 2) (cut : Site → M → ℝ)
    (δ : ℝ) (C : Matrix (Fin l) (Fin a) ℝ) (det : Fin (m+1) → Fin a → ℝ)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest)) (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (χ : Fin m → M → ℝ) (off : ∀ i x, x∈tsupport (cut i) → terminalSlotSwitch χ (target i) x=0)
    (b : Basis (Fin n) ℝ (Eu n)) (hg : ∀ i, ContMDiff IM 𝓘(ℝ) ∞ (fun x => g x i))
    (hc : ∀ i, ContMDiff IM 𝓘(ℝ) ∞ (cut i)) (hs : ∀ i, ContDiffOn ℝ ∞ (fun x => T.slow x i) U)
    (hweight : ∀ i, ContMDiff IM 𝓘(ℝ) ∞ (base.weight i)) (hamp : ContMDiff IM 𝓘(ℝ) ∞ base.pulseAmplitude) :
    let data := registeredSolvedRecipe base g
    let F := referenceGraph u height δ₀
    let cols := actualGraphColumns data P u height δ₀ hi door wk hw
    let φ := fun i (e : Fin l × Fin 3) => T.read (T.masterRow ((recv (order i),e.1),e.2))
    let ψ := fun i x => g (inv x) i
    let amplitude := fun i (e : Fin l × Fin 3) x => δ*siteAmplitude target cut (order i) (inv x)*C.mulVec (det (order i)) e.1
    let diagonal := fun i x t => Fin.lastCases (registeredInitialPulseAngle data cols F (inv x) t) (fun _ => (1:ℝ)) (order i)
    let old := fun i h r x => registeredWeightedPrimitiveSquare b h (diagonal i x ((ψ (Fin.last m) x/r : ℝ) : Real.Angle)) (fderiv ℝ (ψ (order i)) x)
    let waves := fun i h e x => registeredWeightedPrimitiveSquare b h (amplitude i e x) (fderiv ℝ (φ i e) x)
    ∃ C₀ C₁ : ℝ, 0<C₀ ∧ 0<C₁ ∧ ∀ η : ℝ, 0<η → ∃ reserve : ℝ, 0<reserve ∧
    ∀ (r : Fin m → Width) (μ : Fin m → ℝ) (rp : Width) (up : ℝ),
      let st := realize (n:=n) data cols F r μ rp up
      let acc := fun x => pulseK data cols (st m) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
      let four := registeredFundedMasterData packet target recv (fun i => cut i ∘ inv) δ C det
      ∀ (doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F)
        (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x), recipeInitialColumns names F seed cols.weak=cols →
      let valid := actualGraphColumns_valid data P u height δ₀ hu hb hi door wk hw wt unit
      let carr := realize_carries data cols F r μ rp up valid doors (m+1)
      let L := fun x => realizedTerminalSplit data P u height δ₀ hu hb hi door wk hw wt unit r μ rp up doors (inv x)
      ∀ w : Window Reg (InstalledPacket.Label four) Donor Copy n (d+(m+1)) (d+(m+1)),
      (w.scale:ℝ)<reserve → (w.scale:ℝ)/(rp:ℝ)<reserve → w.main=carriedMainPacket T four L id →
      let axes := fun y => recipeCarriedAxes F seed (st (m+1)) carr (inv (w.point y))
      let f := recipeTerminalFrame names data χ inv w.point axes acc
      let rows := ordinaryPositionOrder names f rfl
      let A := registeredNamedGroupData names order w f rows Fin.castSucc b (registeredSolvedSlotMatrix b ψ)
        (fun i => Pi.single i 1)
      ∀ (y : Eu n), w.point y∈K → ∀ h : Fin ((n+1).choose 2),
        let held := fun v => (A v).held (Pi.single h 1)
        let x := w.point y
        let W := fun i => registeredHeldWaveBlock (old i h (rp:ℝ)) (waves i h)
        let J := ContinuousLinearMap.pi (fun i => (W i x).comp (registeredHeldWaveAngularJet (φ i) x (w.scale:ℝ)))
        DifferentiableAt ℝ held y ∧ ‖fderiv ℝ held y-J‖≤(w.scale:ℝ)*C₀+((w.scale:ℝ)/(rp:ℝ))*C₁ ∧
          (w.scale:ℝ)*C₀+((w.scale:ℝ)/(rp:ℝ))*C₁<η := by
  intro data F cols φ ψ amplitude diagonal old waves
  have hsp : ContMDiff IM 𝓘(ℝ,Eu (d+(m+1))) ∞ cols.spare :=
    actualPrincipalGraphAxis_contMDiff u height δ₀ hu hb hi (Fin.last m)
  have hweak (i : Fin k) : ContMDiff IM 𝓘(ℝ,Eu (d+(m+1))) ∞ (fun x => data.weight i x • cols.weak i x) :=
    contMDiffOn_univ.mp <| actualHeightColumns_weighted_weak_contMDiffOn (N:=d+(m+1)) rfl
      data P u height δ₀ hP hiP hu hi door wk hw univ i (hseed i).contMDiffOn
  let valid := actualGraphColumns_valid data P u height δ₀ hu hb hi door wk hw wt unit
  have hp i : ContDiffOn ℝ ∞ (ψ i) U := ((hg i).comp_contMDiffOn hfoot).contDiffOn
  have hphi i e : ContDiffOn ℝ ∞ (φ i e) U := by
    apply ContDiffOn.sum
    intro k _
    exact contDiffOn_const.mul (hs k)
  have hsite i : ContDiffOn ℝ ∞ (fun x => siteAmplitude target cut i (inv x)) U := by
    apply ContDiffOn.sum
    intro j _
    by_cases h : target j=i
    · simpa [h, Function.comp_def] using ((hc j).comp_contMDiffOn hfoot).contDiffOn
    · simpa [h] using (contDiffOn_const (s:=U) (c:=(0:ℝ)) : ContDiffOn ℝ ∞ (fun _ => (0:ℝ)) U)
  have hW i e : ContDiffOn ℝ ∞ (amplitude i e) U := (contDiffOn_const.mul (hsite (order i))).mul contDiffOn_const
  have hDi (i) : ContDiffOn ℝ ∞ (fun a : Eu n × ℝ => diagonal i a.1 (a.2 : Real.Angle)) (U ×ˢ univ) := by
    let b := fun (j : Fin (m+1)) => ContDiffOn ℝ ∞
      (fun a : Eu n × ℝ => Fin.lastCases (motive := fun _ => ℝ) (registeredInitialPulseAngle data cols F (inv a.1) (a.2 : Real.Angle))
        (fun _ => (1:ℝ)) j) (U ×ˢ univ)
    have all (j : Fin (m+1)) : b j := by
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [b] using registeredInitialPulseAngle_smooth data cols F valid hsp hweight hweak hamp inv U hfoot
      · simpa [b] using (contDiffOn_const (s:=U ×ˢ (univ : Set ℝ)) (c:=(1:ℝ)) : ContDiffOn ℝ ∞ (fun _ => (1:ℝ)) _)
    exact all (order i)
  obtain ⟨C₀,C₁,h₀,h₁,buy⟩ := registered_funded_wave_compact_budget b K U compact inside op
    (fun i => ψ (order i)) φ amplitude (ψ (Fin.last m)) diagonal (fun i => hp (order i)) hphi hW (hp _) hDi
  refine ⟨C₀,C₁,h₀,h₁,?_⟩
  intro η hη
  obtain ⟨res,hres,price⟩ := buy η hη
  refine ⟨res,hres,?_⟩
  intro r μ rp up st acc four doors seed same valid' carr L w narrow ratio actual axes f rows A y hy h held x W J
  have carryₚ := realize_carries data cols F r μ rp up valid doors m
  have point i (v : Eu n) :
      held v i=old i h (rp:ℝ) (w.point v) + ∑ e, waves i h e (w.point v)*(-Real.cos (φ i e (w.point v)/(w.scale:ℝ))) := by
    have value := (carried_held_primitive_waves j data P u height δ₀ hu hb hi door wk hw wt unit r μ rp up inv
      T packet target recv cut δ C det names order χ acc off doors seed same w actual rows Fin.castSucc b
      (registeredSolvedSlotMatrix b ψ) (fun i => Pi.single i 1) h i).1 v
    have he := registered_solved_recipe_first base g names χ inv w.point axes acc b v (order i)
    have hn := registeredInitialPulseAngle_carried data cols F valid (st m) carryₚ (inv (w.point v))
      (ψ (Fin.last m) (w.point v)/(rp:ℝ))
    have norm : registeredInitialPulseAngle data cols F (inv (w.point v)) ((ψ (Fin.last m) (w.point v)/(rp:ℝ) : ℝ) : Real.Angle)=
        data.pulseAmplitude (inv (w.point v))*‖acc (inv (w.point v))‖ := by
      simpa [acc,ψ,registeredSolvedRecipe,data,div_eq_mul_inv,mul_comm] using hn
    dsimp only at value he
    rw [he] at value
    simpa only [old,waves,registeredWeightedPrimitiveSquare,diagonal,norm] using value
  have eval (i) :
      DifferentiableAt ℝ (fun v => held v i) y ∧
      ‖fderiv ℝ (fun v => held v i) y - (W i x).comp (registeredHeldWaveAngularJet (φ i) x (w.scale:ℝ))‖≤
        (w.scale:ℝ)*C₀+((w.scale:ℝ)/(rp:ℝ))*C₁ := by
    rw [show (fun v => held v i)=_ from funext (point i)]
    have pay := price (rp:ℝ) (w.scale:ℝ) rp.property w.scale.property narrow ratio w.center y hy i h
    exact ⟨pay.1,pay.2.1⟩
  have jet : HasFDerivAt held (ContinuousLinearMap.pi (fun i => fderiv ℝ (fun v => held v i) y)) y :=
    hasFDerivAt_pi.mpr (fun i => (eval i).1.hasFDerivAt)
  let P₀ := (w.scale:ℝ)*C₀+((w.scale:ℝ)/(rp:ℝ))*C₁
  have posP : 0≤P₀ := add_nonneg (mul_nonneg w.scale.property.le h₀.le)
    (mul_nonneg (div_nonneg w.scale.property.le rp.property.le) h₁.le)
  refine ⟨jet.differentiableAt,?_,?_⟩
  · rw [jet.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ posP
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg posP (norm_nonneg v))).mpr
    intro i
    exact ((fderiv ℝ (fun z => held z i) y-(W i x).comp (registeredHeldWaveAngularJet (φ i) x (w.scale:ℝ))).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (eval i).2 (norm_nonneg v))
  · exact (price (rp:ℝ) (w.scale:ℝ) rp.property w.scale.property narrow ratio w.center y hy
      (order.symm (Fin.last m)) h).2.2

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_solved_carried_held_jet_budget
