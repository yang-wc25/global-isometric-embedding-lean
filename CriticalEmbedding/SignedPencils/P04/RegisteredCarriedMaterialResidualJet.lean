import CriticalEmbedding.SignedPencils.P04.RegisteredResidualCoordinates
import CriticalEmbedding.SignedPencils.P04.RegisteredElectedResidualFields

/-! # Material jet of the actual carried residual on the normal chart

The common transported weak axes identify a genuine registered column
at every nearby native point. Differentiation uses this neighborhood
identity. The raw energy parameter is held fixed throughout.
-/
noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Matrix Set Filter Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Incidence CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P03
open scoped ContDiff BigOperators InnerProductSpace Classical

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n k m N q rest p s t : ℕ} {M Pulse Reg Ord Res Mode Ax Site Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [Fintype Reg] [Fintype Donor] [Fintype Copy]

/-- At any point of the carried graph frame, compute the material
derivative of the residual vector of the indicated primitive stress.
The chart moves at the installed radius; each first, covector Hessian,
mask, raw material column and frame derivative uses that same point. -/
theorem registered_carried_material_residual_jet (P : M → Eu N) (foot : Eu n → M)
    (pulse : Eu n → Pulse) (T : TerminalFourierData Reg Res Mode (Eu n)
      (fun x => normalSpace (I:=𝓘(ℝ,Eu n)) P (foot x)))
    (R cutoff : Res → M × Pulse → ℝ) (A₀ : Res → M × Pulse → Eu 4 →L[ℝ] Eu N)
    (raw : Res → Eu 4 →L[ℝ] Eu N)
    (four : FourPartData Ord Res Ax Mode Site (Eu n)) (recv : Ax → Fin (m+1))
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest)) (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (data : Recipe M m k) (χ : Fin m → M → ℝ) (accel : M → Eu p)
    (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (b : Basis (Fin n) ℝ (Eu n))
    (y : Eu n) (h : Fin ((n+1).choose 2)) :
    let S := fun x => normalSpace (I:=𝓘(ℝ,Eu n)) P (foot x)
    let Ω := referenceNormalSprayGlobalFamily (I:=𝓘(ℝ,Eu n)) P (Prod.fst : M × Pulse → M) R cutoff A₀
    ∀ (hn : ∀ z i u, Ω raw z i u ∈ normalSpace (I:=𝓘(ℝ,Eu n)) P z.1)
      (transport : ∀ x, WithLp 2 (Eu (m+1) × S x) →ₗᵢ[ℝ] Eu p)
      (basis : ∀ x, Eu rest ≃ₗᵢ[ℝ] S x)
      (w : Window Reg (Label four) Donor Copy n p p),
      let G := fun (l : ↥four.residual) (x : Eu n) => Ω raw (foot x,pulse x) l
      let B := fun (l : Res) (x : Eu n) => (Ω raw (foot x,pulse x) l).codRestrict (S x) (hn (foot x, pulse x) l)
      let F := registeredFourSlotData T B
      w.main = carriedMainPacket F four transport recv →
      (∀ᶠ z in 𝓝 y, ∀ i, axes z (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr i)))) =
        terminalWeakReader (transport (w.point z))
          (basis (w.point z) (EuclideanSpace.basisFun (Fin rest) ℝ i))) →
      let f := recipeTerminalFrame names data χ foot w.point axes accel
      ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (H : Eu n → Matrix (Fin n) (Fin t) ℝ)
        (first : Fin s → Fin t → ℝ),
        let φ := fun l : ↥four.residual => T.read (T.residualRow l)
        let mask := fun l : ↥four.residual => four.residualMask l
        let read := fun z => (basis (w.point z)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (S (w.point z)).orthogonalProjectionOnto
        let x := w.point y
        let β := fun l => fderiv ℝ (φ l)
        let wt := fun l a => originalMaskedSquareEntry (terminalCovectorBasis b)
          (fun j => β j a) (fun j => mask j a) l h
        let Q := pencilStressReading (terminalCovectorBasis b) (Pi.single h 1)
        let dw := fun l v => fderiv ℝ (mask l) x v * Q (β l x) (β l x) +
          mask l x * (Q (fderiv ℝ (β l) x v) (β l x) + Q (β l x) (fderiv ℝ (β l) x v))
        let θ := fun l => ((nativePhase (φ l) w.center w.scale y : ℝ) : Real.Angle)
        let r := fun l => fourHarmonicAccelerationColumn (θ l)
        let r₁ := fun l => fourHarmonicAccelerationVelocity (θ l)
        let col := fun z => registeredPrimitiveResidual (registeredNamedGroupData names order w f rows slots b H first z) h
        (∀ l, DifferentiableAt ℝ (G l) x) → DifferentiableAt ℝ read y →
        (∀ l, DifferentiableAt ℝ (φ l) x) → (∀ l, DifferentiableAt ℝ (β l) x) → (∀ l, DifferentiableAt ℝ (mask l) x) →
        DifferentiableAt ℝ col y ∧ ∀ v, fderiv ℝ col y v =
          (∑ l, (wt l x * β l x v) • read y (G l x (r₁ l))) +
          (∑ l, wt l x • (fderiv ℝ read y v) (G l x (r l))) +
          (w.scale : ℝ) • ∑ l, (dw l v • read y (G l x (r l)) + wt l x • read y ((fderiv ℝ (G l) x v) (r l))) := by
  intro S Ω hn transport basis w G B F actual nearby f rows slots H first φ mask read x β wt Q dw θ r r₁ col
    hG hread hφ hβ hm
  let curve := fun z => ∑ l : ↥four.residual, wt l (w.point z) • read z
    (G l (w.point z) (fourHarmonicAccelerationColumn ((nativePhase (φ l) w.center w.scale z : ℝ) : Real.Angle)))
  have same : col =ᶠ[𝓝 y] curve := by
    filter_upwards [nearby] with z hz
    let «D» := registeredNamedGroupData names order w f rows slots b H first z
    change registeredPrimitiveResidual «D» h = _
    rw [← registeredPrimitiveResidual_single]
    have val := registered_carried_weak_vector names order data χ foot axes accel F four transport recv w actual basis z hz
      rows slots b H first h
    have vec := registered_four_slot_vector T B four w z b basis h
    refine val.trans (vec.trans ?_)
    apply Finset.sum_congr rfl
    intro l _
    let a := w.point z
    let u := fourHarmonicAccelerationColumn ((nativePhase (φ l) w.center w.scale z : ℝ) : Real.Angle)
    have proj : (S a).orthogonalProjectionOnto (G l a u) = B l a u :=
      (S a).orthogonalProjectionOnto_mem_subspace_eq_self (B l a u)
    change wt l a • (basis a).symm (B l a u) = wt l a • (basis a).symm ((S a).orthogonalProjectionOnto (G l a u))
    rw [proj]
  have hj := registered_four_slot_material_jet b φ mask G read w.center (w.scale : ℝ) w.scale.property y h hG hread hφ hβ hm
  have hphase (l : ↥four.residual) (z : Eu n) :
      nativePhase (φ l) w.center w.scale z = φ l (w.center + (w.scale : ℝ) • z) / (w.scale : ℝ) := by
    simp [nativePhase, div_eq_inv_mul]
  have hpt (z : Eu n) : w.point z = w.center + (w.scale : ℝ) • z := rfl
  have hcurve_eq : curve = fun z => ∑ l : ↥four.residual, wt l (w.center + (w.scale : ℝ) • z) • read z
      (G l (w.center + (w.scale : ℝ) • z)
        (fourHarmonicAccelerationColumn ((φ l (w.center + (w.scale : ℝ) • z) / (w.scale : ℝ) : ℝ) : Real.Angle))) := by
    funext z; simp only [curve, hpt, hphase]
  have hcurve : DifferentiableAt ℝ curve y := by
    rw [hcurve_eq]; exact hj.1
  refine ⟨hcurve.congr_of_eventuallyEq same,?_⟩
  intro v
  rw [same.fderiv_eq, hcurve_eq]
  have h2 := hj.2 v
  dsimp only [x, r, r₁, θ, wt, β, dw, Q]
  simp only [hpt, hphase]
  exact h2

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_material_residual_jet
