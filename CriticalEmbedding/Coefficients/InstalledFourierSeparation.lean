import CriticalEmbedding.Coefficients.NativeCoefficientInventory
import CriticalEmbedding.Installation.SiteCodeMenu

/-! Fourier separation for the elementary integer rows of the common
material candidate. The finite walls are imposed only on its actual
master coordinates and before any active axis, site or code is fixed. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Incidence Incidence.OldRows Incidence.FundedBaseline Incidence.FundedInventory
  Incidence.MasterGroup Incidence.FundedGraph Incidence.SharpBaseline Incidence.PhysicalRegister
  DenseFundedCharacters DenseRewrittenFunding Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Classical BigOperators Topology

variable {n q : ℕ} {O M : Type*}

abbrev PublicMode (n : ℕ) := SiteCodeMenu.Mode (count n)
abbrev PublicArray (n : ℕ) := MasterSeparationWindow.Raw (fun _ : Fin 2 => Bank n) (fun _ => MasterRegister n)

def firstPublic (l : PublicMode n) : Bank n := .inr (l.2,0)
def secondPublic (l : PublicMode n) : Bank n := .inr (l.2,1)

private theorem public_slots (s : Finset (PublicMode n)) :
    Injective (slot (Row:=fun _ : Fin 2 => Bank n) Sigma.fst (@firstPublic n) (@secondPublic n) s) := by
  let decode (y : Sigma (fun _ : Fin 2 => Bank n)) : Option (PublicMode n × Fin 2) :=
    match y.2 with
    | .inl _ => none
    | .inr (g,k) => some (⟨y.1,g⟩,k)
  have back (p : ↥s × Fin 2) :
      decode (slot (Row:=fun _ : Fin 2 => Bank n) Sigma.fst (@firstPublic n) (@secondPublic n) s p) = some (p.1.val,p.2) := by
    obtain ⟨l,k⟩ := p
    fin_cases k <;> rfl
  intro p q he
  have h := congrArg decode he
  rw [back,back,Option.some.injEq] at h
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact congrArg (fun t : PublicMode n × Fin 2 => t.1) h
  · exact congrArg (fun t : PublicMode n × Fin 2 => t.2) h

def publicArrayOfNumbers (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)) :
    PublicArray n := fun a z => if a=0 then w (.inr (.inr (.inr (.inl z)))) else w (.inr (.inr (.inr (.inr z))))

theorem continuous_publicArrayOfNumbers : Continuous (@publicArrayOfNumbers n) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro z
  by_cases h : a=0 <;> simp only [publicArrayOfNumbers,h,if_true,if_false] <;> exact continuous_apply _

theorem publicArrayOfNumbers_pack (axis : MasterRegister n ⊕ (MasterRegister n ⊕ RemainingRegister n) ≃ Fin (n/20))
    (old : OldRealArray n) (a : PublicArray n) : publicArrayOfNumbers (packCharacterNumbers axis old a) = a := by
  funext i j
  fin_cases i <;> rfl

def publicWall (hn : 100 ≤ n) (j : Wall (Finset.univ : Finset (PublicMode n))) : PublicArray n →L[ℝ] ℝ :=
  wall Sigma.fst (@firstPublic n) (@secondPublic n) (fun _ => registerCoordinate hn) Finset.univ j

theorem publicWall_ne_zero (hn : 100 ≤ n) (j : Wall (Finset.univ : Finset (PublicMode n))) : publicWall hn j ≠ 0 :=
  wall_ne_zero (Row:=fun _ : Fin 2 => Bank n) (Axis:=fun _ : Fin 2 => MasterRegister n)
    Sigma.fst (@firstPublic n) (@secondPublic n) (fun _ => registerCoordinate hn) Finset.univ (public_slots _) j

def separatedPublicNumbers (hn : 100 ≤ n) : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)) :=
  ⋂ j : Wall (Finset.univ : Finset (PublicMode n)), {w | publicWall hn j (publicArrayOfNumbers w) ≠ 0}

theorem separatedPublicNumbers_open (hn : 100 ≤ n) : IsOpen (separatedPublicNumbers hn) :=
  isOpen_iInter_of_finite fun j => (nonzeroLinearFormOpenDense (publicWall hn j) (publicWall_ne_zero hn j)).1.preimage
    continuous_publicArrayOfNumbers

theorem separatedPublicNumbers_meets (hn : 100 ≤ n)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W) (hne : W.Nonempty) :
    (W ∩ separatedPublicNumbers hn).Nonempty := by
  obtain ⟨w,hw⟩ := hne
  obtain ⟨⟨old,seed⟩,he⟩ := packCharacterNumbers_surjective (fundedTorusAxis n) w
  let pack (a : PublicArray n) := packCharacterNumbers (fundedTorusAxis n) old a
  have hc : Continuous pack := (continuous_packCharacterNumbers (fundedTorusAxis n)).comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha,good⟩ := existsAvoidingFiniteLinearZeros (publicWall hn) (publicWall_ne_zero hn)
    (pack ⁻¹' W) (hW.preimage hc) ⟨seed,by simpa only [mem_preimage,pack,he] using hw⟩
  refine ⟨pack a,ha,mem_iInter.mpr fun j => ?_⟩
  change publicWall hn j (publicArrayOfNumbers (packCharacterNumbers _ old a)) ≠ 0
  rw [publicArrayOfNumbers_pack]
  exact good j

/-- Every literally active master primary on a held axis has one owner.
The denominator is common to that owner and the signed frequencies of the
old rows are controlled by their original integer minor tests. -/
theorem elected_integer_row_separation (hn : 100 ≤ n) {pos : 0<n} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) (MasterRegister n) (PrimaryLabel n) (primaryTemplate n) Nmin)
    (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    {F : M → Type*} (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M F)
    {Site : Type*} [Fintype Site] (D : SlowDebit.FourPartData O (OldLabel n) (Fin q) (PublicMode n) Site M)
    (target : Site → Fin q) (cut : Site → M → ℝ) (receiver : Fin q → Fin 2)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V : Fin q → Fin (colors n) → ℝ) :
    (withElectedRows T Sigma.fst (@firstPublic n) (@secondPublic n) register z.oldRows z.elementary).RowSeparation
      (SiteCodeMenu.fromCode D target cut receiver C V) := by
  let data := SiteCodeMenu.fromCode D target cut receiver C V
  let numbers : PublicArray n := fun a => scaledIntegerVector (z.elementary a) (z.masterScale a)
  have he : publicArrayOfNumbers (z.normalized (fundedTorusAxis n)) = numbers :=
    publicArrayOfNumbers_pack (fundedTorusAxis n) _ numbers
  have all (j : Wall (Finset.univ : Finset (PublicMode n))) : publicWall hn j numbers ≠ 0 := by
    rw [← he]
    exact mem_iInter.mp hz j
  have owner (i : Fin q) (_ : i ∈ data.axes) (p : PublicMode n × Fin 3)
      (hp : p ∈ TerminalFourierData.activeMasterLabels data i) (q : PublicMode n × Fin 3)
      (hq : q ∈ TerminalFourierData.activeMasterLabels data i) :
      p.1.1 = q.1.1 :=
    SiteCodeMenu.actual_same_owner D target cut receiver _ i p q hp hq
  apply rowSeparation_of_normalized_window T Sigma.fst (@firstPublic n) (@secondPublic n) register data (by omega)
    z.primeTests z.elementary z.masterScale owner
  apply normalized_separation Sigma.fst (@firstPublic n) (@secondPublic n) (fun _ => registerCoordinate hn)
    data register numbers owner
  intro i t
  let lift (x : Triple (axisModes data i.val)) : Triple (Finset.univ : Finset (PublicMode n)) :=
    (⟨x.1.val,Finset.mem_univ _⟩,x.2)
  have inj : Injective lift := by
    intro x y h
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact congrArg (fun s : Triple (Finset.univ : Finset (PublicMode n)) => s.1.val) h
    · exact congrArg (fun s : Triple (Finset.univ : Finset (PublicMode n)) => s.2) h
  cases t with
  | inl p => exact all (.inl ⟨(lift p.val.1,lift p.val.2),fun h => p.property (inj h)⟩)
  | inr p => exact all (.inr (lift p.1,lift p.2))

#print axioms separatedPublicNumbers_meets
#print axioms elected_integer_row_separation

end CriticalEmbedding.Coefficients.FlagStarRows
