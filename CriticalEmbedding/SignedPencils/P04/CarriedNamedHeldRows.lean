import CriticalEmbedding.SignedPencils.P04.RegisteredPublicHarmonic

/-! # The funded packet and the old square in the same held coordinate

The recipe uses the complete graph seed, the original funded site
cutoffs and the detector of the same vertical output. No estimate for
a held projection is assumed. The off-switch identity removes the old
gain from the actual master contribution.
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
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 CriticalEmbedding.Convergence.Smoothing
open scoped BigOperators Classical ContDiff InnerProductSpace

set_option maxHeartbeats 1000000

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n d m k a l q t v depth rest : ℕ} {M Ord Res Reg Site Donor Copy : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
    [Fintype Reg] [Fintype Site] [Fintype Donor] [Fintype Copy]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Modes" => Fin 2 × Fin l
local notation "Width" => FiniteInstallationFamily.Scale

theorem recipe_gain_site_amplitude {p : ℕ} (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (data : Recipe M m k) (χ : Fin m → M → ℝ) (inv : Eu n → M) (point : Eu n → Eu n)
    (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (accel : M → Eu p) (C : ℝ) (y : Eu n) (i : Fin (m+1))
    (target : Site → Fin (m+1)) (cut : Site → M → ℝ)
    (off : ∀ s x, x ∈ tsupport (cut s) → terminalSlotSwitch χ (target s) x = 0) :
    let f := recipeTerminalFrame names data χ inv point axes accel
    let x := inv (point y)
    f.gain C (registeredFundedPosition names i) y * siteAmplitude target cut i x = siteAmplitude target cut i x := by
  intro f x
  unfold siteAmplitude
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : target s=i
  · rw [if_pos hi]
    by_cases hc : cut s x=0
    · simp [hc]
    · have hc' := off s x (subset_tsupport _ hc)
      rw [hi] at hc'
      have gain : f.gain C (registeredFundedPosition names i) y = 1 := by
        revert hc'
        refine Fin.lastCases ?_ (fun b => ?_) i
        · intro _
          simp [f,OldFrame.gain,recipeTerminalFrame,recipeKind,registeredFundedPosition]
        · intro h
          have h' : χ b (inv (point y))=0 := by simpa only [terminalSlotSwitch_ordinary] using h
          simp [f,OldFrame.gain,recipeTerminalFrame,recipeKind,registeredFundedPosition,h']
      rw [gain,one_mul]
  · simp [hi]

/-- The complete C51 frame uses the same measured and pulse tests as
the terminal split of the actual graph, at every vertical position. -/
theorem recipe_carried_vertical_axis {p : ℕ} (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
    (weak : Fin k → M → Eu p) (st : State M p) (carried : Carries (n:=n) F st)
    (x : M) (i : Fin (m+1)) :
    recipeCarriedAxes F seed st carried x (EuclideanSpace.basisFun (Fin q) ℝ (registeredFundedPosition names i)) =
      st.read (initialRegisteredAxis (recipeInitialColumns names F seed weak) (registeredMasterSlot i)) x := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simpa [registeredFundedPosition,registeredMasterSlot,recipePulseIndex,initialRegisteredAxis] using
      recipeCarriedAxes_pulse names F seed weak st carried x
  · simpa [registeredFundedPosition,registeredMasterSlot,initialRegisteredAxis] using
      recipeCarriedAxes_measured names F seed weak st carried a x

theorem carried_named_held_product {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (data : Recipe M m k) (P u : M → Eu d)
    (b : M → Eu (m+1)) (δ₀ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u)
    (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (wk : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → wk i x ∈ normalSpace (I:=IM) P x)
    (wt : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (wk i x) (wk i x)=1)
    (r : Fin m → Width) (μ : Fin m → ℝ) (rp : Width) (up : ℝ)
    (inv : Eu n → M) (T : TerminalFourierData Reg Res Modes (Eu n) (fun x => normalSpace (I:=IM) P (inv x)))
    (base : FourPartData Ord Res (Fin (m+1)) Modes Site (Eu n))
    (target : Site → Fin (m+1)) (receiver : Fin (m+1) → Fin 2) (cut : Site → M → ℝ)
    (δ : ℝ) (C : Matrix (Fin l) (Fin a) ℝ) (detector : Fin (m+1) → Fin a → ℝ)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest)) (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (χ : Fin m → M → ℝ) (accel : M → Eu (d+(m+1)))
    (off : ∀ s x, x ∈ tsupport (cut s) → terminalSlotSwitch χ (target s) x = 0) :
    let F := referenceGraph u b δ₀
    let cols := actualGraphColumns data P u b δ₀ hi door wk hw
    let st := realize (n:=n) data cols F r μ rp up
    let four := registeredFundedMasterData base target receiver (fun s => cut s ∘ inv) δ C detector
    ∀ (doors : ∀ j≤m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F)
      (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x), recipeInitialColumns names F seed cols.weak = cols →
    let valid := actualGraphColumns_valid data P u b δ₀ hu hb hi door wk hw wt unit
    let carr := realize_carries data cols F r μ rp up valid doors (m+1)
    let L := fun x => realizedTerminalSplit data P u b δ₀ hu hb hi door wk hw wt unit r μ rp up doors (inv x)
    ∀ w : Window Reg (InstalledPacket.Label four) Donor Copy n (d+(m+1)) (d+(m+1)),
    w.main = carriedMainPacket T four L id →
    let axes := fun y => recipeCarriedAxes F seed (st (m+1)) carr (inv (w.point y))
    let f := recipeTerminalFrame names data χ inv w.point axes accel
    ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin t) (b₀ : Basis (Fin n) ℝ (Eu n))
      (H : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin t → Fin v → ℝ) (y U V : Eu n) (i : Fin (verticalSlotCount n)),
    let A := registeredNamedGroupData names order w f rows slots b₀ H first y
    let g := registeredFundedPosition names (order i)
    let x := w.point y
    let d₀ := terminalCovectorBasis b₀
    let ξ := if hk : f.kind g=.ordinary then d₀.equivFun.symm ((H x).mulVec (first (slots (rows ⟨g,hk⟩))))
      else fderiv ℝ (f.phase g) x
    let diag := if f.kind g=.ordinary then (1:ℝ) else f.gain w.C g y * f.modelWeight w.C g y
    let φ := fun (t : Modes) (h : Fin 3) => T.read (T.masterRow (t,h))
    A.held (registeredStressCoordinates b₀ j (j.symm (symmetricSquareProduct (Eu n) U V))) i =
      diag * (ξ U * ξ V) + δ * siteAmplitude target cut (order i) (inv x) *
        ∑ l, C.mulVec (detector (order i)) l * ∑ h : Fin 3,
          -Real.cos (φ (receiver (order i),l) h x/(w.scale:ℝ)) *
          fderiv ℝ (φ (receiver (order i),l) h) x U * fderiv ℝ (φ (receiver (order i),l) h) x V := by
  intro F cols st four doors seed same valid carr L w installed axes f rows slots b₀ H first y U V i A g x d₀ ξ diag φ
  let idx := order i
  let master := fun (U V : Eu n) => ∑ l, C.mulVec (detector idx) l * ∑ h : Fin 3,
    -Real.cos (φ (receiver idx,l) h x/(w.scale:ℝ)) * fderiv ℝ (φ (receiver idx,l) h) x U *
      fderiv ℝ (φ (receiver idx,l) h) x V
  let p := siteAmplitude target cut idx (inv x)
  have axis : axes y (EuclideanSpace.basisFun (Fin q) ℝ g) = terminalNamedAxis (L x) idx := by
    have left := recipe_carried_vertical_axis names F seed cols.weak (st (m+1)) carr (inv x) idx
    rw [same] at left
    have right := (realizedTerminalSplit_registeredWeak data P u b δ₀ hu hb hi door wk hw wt unit
      r μ rp up doors (inv x)).2 (registeredMasterSlot idx)
    rw [terminalOptionSlot_registeredMasterSlot] at right
    exact left.trans right.symm
  have cash (U V : Eu n) : inner ℝ (f.frame y (EuclideanSpace.basisFun (Fin q) ℝ g))
      (packetAcceleration w.main w.center w.scale y U V) = δ * p * master U V := by
    change inner ℝ (axes y _) _ = _
    rw [axis,installed]
    exact realized_funded_master_tensor data P u b δ₀ hu hb hi door wk hw wt unit r μ rp up doors inv T
      base target receiver cut δ C detector w.center w.scale y U V idx
  have sym : master V U = master U V := by
    unfold master
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun g : ℝ => C.mulVec (detector idx) j * g)
    apply Finset.sum_congr rfl
    intro h _
    ring
  have gain : f.gain w.C g y * p = p :=
    recipe_gain_site_amplitude names data χ inv w.point axes accel w.C y idx target cut off
  rw [registered_named_held_product j names order w f rows slots b₀ H first y U V i,cash U V,cash V U,sym]
  change diag * (ξ U * ξ V) + f.gain w.C g y * (δ * p * master U V + δ * p * master U V) / 2 =
    diag * (ξ U * ξ V) + δ * p * master U V
  linear_combination (δ * master U V) * gain

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.carried_named_held_product
