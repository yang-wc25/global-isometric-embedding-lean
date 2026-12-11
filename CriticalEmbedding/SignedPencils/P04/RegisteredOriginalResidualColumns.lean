import CriticalEmbedding.SignedPencils.P04.RegisteredRawResidualJet
import CriticalEmbedding.SignedPencils.P03.RegisteredSubmersionMargin
import CriticalEmbedding.Stress.ReferenceNormalSprayTerminalAcceleration

/-! # Original normal-spray values in the registered material columns

The local frame and its seed are chosen before every raw parameter. On
the actual carried chart, each primitive residual column uses the same
four-slot coefficient, the original character differential and its own
mask. Labels outside the terminal inventory give zero entries.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Endpoint CriticalEmbedding.Incidence
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.SignedPencils.P03
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients CriticalEmbedding.Installation.NativeAccelerationJets
open scoped Classical InnerProductSpace ContDiff BigOperators

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n d m k q : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

private theorem residual_inventory_sum {«ι» W X : Type*} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Basis (Fin n) ℝ X) (L : Finset «ι») (β : «ι» → X)
    (a : «ι» → ℝ) (v : «ι» → W) (h : Fin ((n+1).choose 2)) :
    (∑ i : ↥L, originalMaskedSquareEntry b (fun k : ↥L => β k) (fun k : ↥L => a k) i h • v i) =
    ∑ i : «ι», originalMaskedSquareEntry b β (fun k => if k ∈ L then a k else 0) i h • v i := by
  change (∑ i : ↥L, originalMaskedSquareEntry b β a ↑i h • v ↑i) = _
  rw [Finset.sum_coe_sort L (fun i => originalMaskedSquareEntry b β a i h • v i)]
  calc
    _ = ∑ i ∈ L, originalMaskedSquareEntry b β (fun k => if k ∈ L then a k else 0) i h • v i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [originalMaskedSquareEntry,if_pos hi]
    _ = _ := Finset.sum_subset (Finset.subset_univ L) fun i _ hnot => by
      simp [originalMaskedSquareEntry,hnot]

theorem exists_registered_original_residual_columns {Reg Ord Res Mode Ax Site Donor Copy Pulse : Type*}
    [Fintype Res] [DecidableEq Res]
    [Fintype Reg] [Fintype Donor] [Fintype Copy] {s t : ℕ} (data : Recipe M m k) (P u : M → Eu d)
    (b : M → Eu (m+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u)
    (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b) (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (hP : ContMDiff IM 𝓘(ℝ,Eu d) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) P x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → Eu d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x) = 1)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin (d-n))) (x₀ : M) :
    let F := referenceGraph u b δ
    let cols := actualGraphColumns data P u b δ hi door v hv
    let S := fun x => normalSpace (I:=IM) P x
    let U := {x | ‖(S x).starProjection - (S x₀).starProjection‖ < 1}
    IsOpen U ∧ x₀ ∈ U ∧
    ∃ frame : ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] S x,
    ∃ seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x,
      recipeInitialColumns names F seed cols.weak = cols ∧
      (∀ j, ContMDiffOn IM 𝓘(ℝ,Eu d) ∞
        (fun x => (frame x (EuclideanSpace.basisFun (Fin (d-n)) ℝ j)).val) U) ∧
      (∀ i, ContMDiffOn IM 𝓘(ℝ,Eu (d+(m+1))) ∞
        (fun x => (seed x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) U) ∧
      ∀ (r : Fin m → FiniteInstallationFamily.Scale) (μ : Fin m → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ),
        let st := realize (n:=n) data cols F r μ rp up
        ∀ (doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F)
          (inv : Eu n → M) (pulse : Eu n → Pulse) (T : TerminalFourierData Reg Res Mode (Eu n) (fun z => S (inv z)))
          (four : FourPartData Ord Res Ax Mode Site (Eu n)) (recv : Ax → Fin (m+1)) (pay : Donor → Fin m)
          (phase strength : Fin (m+1) → Eu n → ℝ) (initial : Window Reg (Label four) Donor Copy n (d+(m+1)) (d+(m+1)))
          (R cutoff : Res → M × Pulse → ℝ) (A₀ : Res → M × Pulse → (Eu 4 →L[ℝ] Eu d))
          (normal : ∀ z i v, A₀ i z v ∈ S z.1),
          let valid := actualGraphColumns_valid data P u b δ hu hb hi door v hv weight unit
          let carries := realize_carries data cols F r μ rp up valid doors (m+1)
          let L := fun z => realizedTerminalSplit data P u b δ hu hb hi door v hv weight unit r μ rp up doors (inv z)
          let Ω := referenceNormalSprayGlobalFamily (I:=IM) P (Prod.fst : M × Pulse → M) R cutoff A₀
          ∃ hΩ : ∀ raw z i v, Ω raw z i v ∈ S z.1,
          let B := fun (raw : Res → Eu 4 →L[ℝ] Eu d) (l : Res) (z : Eu n) =>
            (Ω raw (inv z,pulse z) l).codRestrict (S (inv z)) (hΩ raw (inv z,pulse z) l)
          let w := fun raw => carriedTerminalWindow (registeredFourSlotData T (B raw)) four L recv pay
            phase strength ((st (m+1)).F ∘ inv) initial
          let axes := fun y => recipeCarriedAxes F seed (st (m+1)) carries (inv (initial.point y))
          ∀ (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (χ : Fin m → M → ℝ) (accel : M → Eu (d+(m+1))),
          let f := recipeTerminalFrame names data χ inv initial.point axes accel
          ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (primal : Basis (Fin n) ℝ (Eu n))
            (H : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ)
            (y : Eu n) (h : Fin ((n+1).choose 2)),
          let col := fun raw => registeredPrimitiveResidual
            (registeredNamedGroupData names order (w raw) f rows slots primal H first y) h
          let x := initial.point y
          let β := fun l : Res => fderiv ℝ (T.read (T.residualRow l)) x
          let mask := fun l : Res => if l ∈ four.residual then four.residualMask l x else 0
          let θ := fun l : Res => ((nativePhase (T.read (T.residualRow l)) initial.center initial.scale y : ℝ) : Real.Angle)
          let dir := fun l => fourHarmonicAccelerationColumn (θ l)
          let coord := (frame (inv x)).symm.toContinuousLinearEquiv.toContinuousLinearMap
          let c := fun l => originalMaskedSquareEntry (terminalCovectorBasis primal) β mask l h
          let read := registeredRawResidualRead (coord.comp (S (inv x)).orthogonalProjectionOnto) dir c
          (∀ raw, col raw = ∑ l : Res, c l • coord (B raw l x (dir l))) ∧
          ((∀ i, 0 < R i (inv x,pulse x)) →
          (∀ i, cutoff i (inv x,pulse x) = 1) →
            (HasFDerivAt col (read.comp (fderiv ℝ (fun raw => Ω raw (inv x,pulse x)) 0)) 0 ∧
              ∀ (Z : Res → Eu 4 →L[ℝ] Eu d) (hn : ∀ i a, Z i a ∈ S (inv x)),
                (∀ i, (∑ j : Fin 4, ⟪A₀ i (inv x,pulse x) (EuclideanSpace.single j 1),Z i (EuclideanSpace.single j 1)⟫_ℝ) = 0) →
                fderiv ℝ col 0 Z = ∑ l : Res, c l • coord ⟨Z l (dir l),hn l (dir l)⟩)) := by
  intro F cols S U
  obtain ⟨op,inside,frame,seed,same,hs,ht,weak⟩ :=
    exists_registered_vector_residual_frame (Reg:=Reg) (Ord:=Ord) (Res:=Res) (Mode:=Mode)
      (Ax:=Ax) (Site:=Site) (Donor:=Donor) (Copy:=Copy) (s:=s) (t:=t) data P u b δ hu hb hi hP hiP door v hv weight unit names x₀
  refine ⟨op,inside,frame,seed,same,hs,ht,?_⟩
  intro r μ rp up st doors inv pulse T four recv pay phase strength initial R cutoff A₀ normal valid carries L Ω
  obtain ⟨hΩ,_⟩ := referenceNormalSprayGlobalFamily_installedAcceleration (I:=IM) P inv pulse T four
    (fun x => terminalWeakReader (L x)) (fun i x => terminalNamedAxis (L x) (recv i)) R cutoff A₀ normal
  refine ⟨hΩ,?_⟩
  intro B w axes order χ accel f rows slots primal H first y h col x β mask θ dir coord c read
  have value (raw : Res → Eu 4 →L[ℝ] Eu d) : col raw = ∑ l : Res, c l • coord (B raw l x (dir l)) := by
    let A := registeredNamedGroupData names order (w raw) f rows slots primal H first y
    change registeredPrimitiveResidual A h = _
    rw [← registeredPrimitiveResidual_single]
    calc
      A.residual (Pi.single h 1) = _ := weak r μ rp up doors inv (registeredFourSlotData T (B raw))
        four recv pay phase strength initial order χ accel rows slots primal H first y h
      _ = _ := (registered_four_slot_vector T (B raw) four (w raw) y primal (fun z => frame (inv z)) h).trans
        (residual_inventory_sum (terminalCovectorBasis primal) four.residual β (fun l => four.residualMask l x)
          (fun l => coord (B raw l x (dir l))) h)
  refine ⟨value,?_⟩
  intro positive plateau
  obtain ⟨hmem,hjet⟩ := registered_global_spray_residual_jet (I:=IM) P (Prod.fst : M × Pulse → M)
    R cutoff A₀ normal (inv x,pulse x) positive plateau coord θ primal β mask
  let g := fun raw : Res → Eu 4 →L[ℝ] Eu d => ∑ l : Res, c l • coord (B raw l x (dir l))
  have same : col = g := funext value
  rw [same]
  exact ⟨(hjet h).2.1,(hjet h).2.2⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_original_residual_columns
