import CriticalEmbedding.Coefficients.InstalledReferenceFourier
import CriticalEmbedding.Coefficients.NativeInvoiceGluing
import CriticalEmbedding.Coefficients.NativeFundedShapePrices

/-! The six prices used by the physical terminal window are independent
of all pulse and terminal widths. The material phases come directly
from the registered integer characters and the two original banks. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Filter Bundle Manifold GlobalEmbedding.Paper
open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.NewBatch09
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
private abbrev OldWidth := {r : ℝ // 0<r}

section Prices

variable {n m N d : ℕ} {Ord Res Ax Mode Site Lab : Type*}

/- As in FundedShapeCaps.ofNative, expand the two price tables before
the physical window is constructed. Their six scalar bounds depend
only on the insertion operators, never on the three radius fields. -/
private abbrev WindowSlots (N : ℕ) := (Fin 2 → Eu N) × (Fin 2 → Eu N)

private abbrev windowSlotInsertion (side : Bool) (h : Fin 2) : Eu N →L[ℝ] WindowSlots N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun (v : Eu N) => if side then (0,fun k => if h=k then v else 0) else (fun k => if h=k then v else 0,0)
    map_add' := by
      intro u v
      cases side <;> apply Prod.ext <;> funext k <;> by_cases eqn : h=k <;> simp [eqn]
    map_smul' := by
      intro c v
      cases side <;> apply Prod.ext <;> funext k <;> by_cases eqn : h=k <;> simp [eqn] }

private abbrev windowHalfSlot (sine : Bool) : StrongDual ℝ (Eu n) →L[ℝ] WindowSlots n :=
  let sharp := (InnerProductSpace.toDual ℝ (Eu n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  if sine then (-(2:ℝ)⁻¹) • (windowSlotInsertion false 0).comp sharp
  else ((2:ℝ)⁻¹) • (windowSlotInsertion true 0).comp sharp

private abbrev windowMainPrices (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (r : {t : ℝ // 0<t})
    (mask : Label H → ℝ) (weakSlot : ↥H.residual → Bool × Fin 2 → ℝ) (C P : ℝ) (J N m : ℕ) :
    PacketPrices (Label H) where
  mask := mask
  transport :=
    let amt := (2:ℝ)^(J+1)*C*C
    Sum.elim (fun _ => P+((m+1:ℕ):ℝ)*amt) (fun _ => amt)
  accel := fun i => ∑ c : Bool × Fin 2, ‖windowSlotInsertion (N:=N) c.1 c.2‖*
    Sum.elim weakSlot (fun (j : MasterEntry H) (c : Bool × Fin 2) => if c.1=false ∧ c.2=0 then
      |-(H.masterAmplitude*H.code j.1 j.2.2.1)| * C else 0) i c
  rMask := fun _ => r
  rTransport := fun _ => r
  rAccel := fun _ => r

private abbrev windowTangentPrices (r : {t : ℝ // 0<t}) (R : MainPacket.Event Lab d → ℝ) (L : ℝ) :
    PacketPrices (MainPacket.Event Lab d) where
  mask := fun _ => 1
  transport := fun _ => L
  accel := fun o => ‖windowHalfSlot (n:=n) (MainPacket.eventSine o)‖*R o
  rMask := fun _ => r
  rTransport := fun _ => r
  rAccel := fun _ => r

/-- Unit widths give exactly the same totals and row charges as the
physical widths since none of the six totals uses a radius field. -/
def explicitWindowPrices
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask coef : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ) :
    HistoryPrices :=
  let one : OldWidth := ⟨1,zero_lt_one⟩
  let main := windowMainPrices H one mask slots C proj J N m
  let tang := windowTangentPrices (n:=n) one cov inversePrice
  { main := ⟨max main.total 0,le_max_right _ _⟩
    tangent := ⟨max tang.total 0,le_max_right _ _⟩
    oldFirst := ⟨max C 0,le_max_right _ _⟩
    columnPositive := ⟨max C 0,le_max_right _ _⟩
    mainError := ⟨max (∑ i : Label H × Fin N,
      (coef i.1*main.mask i.1*main.accel i.1)*((2:ℝ)^J*main.transport i.1)) 0,le_max_right _ _⟩
    donorError := ⟨max ((2:ℝ)^J*C) 0,le_max_right _ _⟩ }

theorem explicitWindowPrices_covers {Reg : Type*}
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask coef : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ)
    (r : OldWidth) (w : Window Reg (Label H) (Fin m) (Fin 2) n N N)
    (hmain : w.mainPrices=windowMainPrices H r mask slots C proj J N m)
    (htan : w.tangentPrices=windowTangentPrices (n:=n) r cov inversePrice)
    (hold : w.oldPrice=C) (hcol : ∀ j,w.columnPrice j=C)
    (hcoef : ∀ i,w.coeffPrice i=coef i.1*w.mainPrices.mask i.1*w.mainPrices.accel i.1)
    (herr : ∀ i,w.mainError i=(2:ℝ)^J*w.mainPrices.transport i.1)
    (hdonor : ∀ j,w.donorError j=(2:ℝ)^J*C) :
    (explicitWindowPrices H J m N mask coef proj C inversePrice slots cov).Covers w := by
  unfold HistoryPrices.Covers
  simp only [hcoef,herr,hmain,htan,hold,hcol,hdonor]
  exact ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _,fun _ => le_max_left _ _,
    le_max_left _ _,fun _ => le_max_left _ _⟩

end Prices

open Coefficients Coefficients.FlagStarRows Coefficients.Continuation
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.BaselineBlocks
open Installation.ElectedHarmonics Installation.MasterSeparationWindow Matrix
open scoped AtlasParameterInstances

private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

variable {n d k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory (IM n) M n pos) {Ord : Type*} {Nmin : Fin 2 → ℕ}
local notation "Ax" => Fin («D».beforePulse+1)
open Coefficients.DirectedMasterFunding

variable {Q Ax' Site' : Type*}

private abbrev windowFourierTable {W : Eu n → Type*} {Nmin : Fin 2 → ℕ}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ) (inv : Eu n → M) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W :=
  withElectedRows {T with slow := fun x => masterSlowMap (fundedTorusAxis n) raw (inv x)}
    Sigma.fst (@firstPublic n) (@secondPublic n) Installation.MasterSeparationWindow.register z.oldRows z.elementary

private theorem window_dot_extend {P Q : Type*} [Fintype P] [Fintype Q] (e : P ↪ Q) (a : P → ℤ) (v : Q → ℝ) :
    dotProduct (fun j => ((extendRegister (S := ℤ) e a j : ℤ) : ℝ)) v = ∑ i, (a i : ℝ)*v (e i) := by
  classical
  unfold dotProduct
  let g (j : Q) := ((extendRegister (S := ℤ) e a j : ℤ) : ℝ)*v j
  change (∑ j,g j)=_
  calc
    _ = ∑ j ∈ Finset.univ.map e,g j := (Finset.sum_subset (Finset.subset_univ _) (by
      intro j _ hj
      have h : ¬∃ i, e i=j := by
        rintro ⟨i,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      simp [g,extendRegister,Function.partialInv,h])).symm
    _ = _ := by simp [g,extendRegister_apply]

private theorem window_bank_primary {I₀ : Type*} (G : PhysicalVertices n I₀ → M → ℝ)
    (a : Fin 2) (p : Fin (count n) × Fin 3) (x : M) :
    CoupledQuint.bankPotential G a (CoupledQuint.publicCoefficient p) x =
      ![G (.inr (a,.inr (p.1,0))) x,G (.inr (a,.inr (p.1,1))) x,
        G (.inr (a,.inr (p.1,0))) x + G (.inr (a,.inr (p.1,1))) x] p.2 := by
  classical
  unfold CoupledQuint.bankPotential linearMaterialPotential
  rw [Fintype.sum_sum_type]
  simp only [CoupledQuint.publicCoefficient,zero_mul,Finset.sum_const_zero,zero_add,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · rcases p with ⟨g,j⟩
    fin_cases j <;> norm_num [inGroup,MasterGroup.primary,Fin.sum_univ_two]
  · intro k _ diff
    simp [inGroup,Ne.symm diff]
  · simp

private theorem window_public_phase {W : Eu n → Type*} {Nmin : Fin 2 → ℕ}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ) (inv : Eu n → M)
    (a : Fin 2) (p : Fin (count n) × Fin 3) :
    let F := windowFourierTable «D» T z raw inv
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    F.read (F.masterRow (⟨a,p.1⟩,p.2)) =
      CoupledQuint.bankPotential G a (CoupledQuint.publicCoefficient p) ∘ inv := by
  intro F G
  funext x
  let slow := masterSlowMap (fundedTorusAxis n) raw (inv x)
  let reg := Installation.MasterSeparationWindow.register (n:=n) a
  have coordinate (j : MasterRegister n) :
      slow (reg j) = raw (.inl (basicInput n (Fin «D».ordinaryCount) (RemainingRegister n) a j)) (inv x) := by
    change masterSlowMap (fundedTorusAxis n) raw (inv x) (Installation.MasterSeparationWindow.register a j) = _
    rw [← fundedTorusAxis_public]
    fin_cases a <;> simp [masterSlowMap,basicInput]
  have entry (i : Fin 2) :
      F.read (extendRegister (S := ℤ) reg (fun j => z.elementary a (.inr (p.1,i),j))) x =
        publicScalar (fundedTorusAxis n) z raw a p.1 i (inv x) := by
    change dotProduct (fun k => ((extendRegister (S := ℤ) reg (fun j => z.elementary a (.inr (p.1,i),j)) k : ℤ) : ℝ)) slow = _
    rw [window_dot_extend,publicScalar_eq]
    simp only [coordinate]
  change F.read (F.masterRow (⟨a,p.1⟩,p.2)) x = CoupledQuint.bankPotential G a (CoupledQuint.publicCoefficient p) (inv x)
  rw [window_bank_primary]
  rcases p with ⟨l,j⟩
  fin_cases j
  · exact entry 0
  · exact entry 1
  · change F.read (F.primaryU ⟨a,l⟩ + F.primaryV ⟨a,l⟩) x =
      publicScalar (fundedTorusAxis n) z raw a l 0 (inv x) + publicScalar (fundedTorusAxis n) z raw a l 1 (inv x)
    have sum : F.read (F.primaryU ⟨a,l⟩ + F.primaryV ⟨a,l⟩) x = F.read (F.primaryU ⟨a,l⟩) x + F.read (F.primaryV ⟨a,l⟩) x := by
      have h := (F.physicalReading 1 x).map_add (F.primaryU ⟨a,l⟩) (F.primaryV ⟨a,l⟩)
      change F.read (F.primaryU ⟨a,l⟩ + F.primaryV ⟨a,l⟩) x / 1 =
        F.read (F.primaryU ⟨a,l⟩) x / 1 + F.read (F.primaryV ⟨a,l⟩) x / 1 at h
      simpa only [div_one] using h
    exact sum.trans (congrArg₂ (·+·) (entry 0) (entry 1))

/-- The original slow scalar on a funded label. Every occurrence of the
same old row or bank character has the same material phase. -/
def fundedMaterialPhase (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ)
    (inv : Eu n → M) (H : SlowDebit.FourPartData Q (OldLabel n) Ax' (PublicMode n) Site' (Eu n)) :
    Label H → Eu n → ℝ :=
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n))
    (fun j => raw (.inl j))
  Sum.elim (fun j => G (.inl (.inl j.val)) ∘ inv)
    (fun j => CoupledQuint.bankPotential G j.2.2.1.val.1
      (CoupledQuint.publicCoefficient (j.2.2.1.val.2,j.2.2.2)) ∘ inv)

theorem fundedMaterialPhase_smooth (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i,ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (H : SlowDebit.FourPartData Q (OldLabel n) Ax' (PublicMode n) Site' (Eu n))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (inside : U⊆e.target) :
    ∀ i,ContDiffOn ℝ ∞ (fundedMaterialPhase «D» z raw e.symm H i) U := by
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n))
    (fun j => raw (.inl j))
  have hg (i : PhysicalVertices n (Fin «D».ordinaryCount)) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun j => smooth (.inl j))
  have pull (g : M → ℝ) (reg : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ g) :
      ContDiffOn ℝ ∞ (g ∘ (e.symm : Eu n → M)) U :=
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono inside
  intro i
  cases i with
  | inl j => exact pull _ (hg _)
  | inr j => exact pull _ (linearMaterialPotential_smooth _ _ (fun k => hg (.inr (j.2.2.1.val.1,k))))

/-- Registering the actual Fourier coefficients preserves precisely
these phases, for every placement and every material pulse reading. -/
theorem carried_phase_fundedMaterialPhase {N : ℕ} {W : Eu n → Type*}
    [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
    (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ) (inv : Eu n → M)
    (source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (H : SlowDebit.FourPartData Q (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n) Site' (Eu n))
    (L : ∀ x,WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N) :
    (fundedCarriedMainPacket (windowFourierTable «D» source z raw inv) H L id).phase=
      fundedMaterialPhase «D» z raw inv H := by
  let T := windowFourierTable «D» source z raw inv
  funext i
  have read : (fundedCarriedMainPacket T H L id).phase i = T.read (baseRow T H i) := by
    funext x
    cases i with
    | inl j => exact div_one (T.read (T.residualRow j.val) x)
    | inr j => exact div_one (T.read (T.masterRow (j.2.2.1.val,j.2.2.2)) x)
  refine read.trans ?_
  cases i with
  | inl j =>
    funext x
    exact (oldScalar_eq_integer_read (fundedTorusAxis n) z raw j.val (inv x)).symm
  | inr j =>
    exact window_public_phase «D» source z raw inv j.2.2.1.val.1 (j.2.2.1.val.2,j.2.2.2)

#print axioms explicitWindowPrices_covers
#print axioms carried_phase_fundedMaterialPhase

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
