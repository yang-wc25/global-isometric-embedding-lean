import CriticalEmbedding.Feedback.HistoryQuarticAvoidance
import CriticalEmbedding.Feedback.HistoryRawStrata
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

/-! # Ordinary and mixed tests on the same original quartic draw

Zero padding and repeated letters retain their original coordinates.
The signed physical wavelength coefficients are collected before the
two distinct surviving labels are exposed to the raw section estimate.
-/

noncomputable section
open Set Function MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ENNReal NNReal ContDiff
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint NativeStress CriticalEmbedding.Phase1 SignedPencils.P04
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

/-- The three values encode one negative occurrence, a zero padding
slot, and one positive occurrence of an actual registered letter. -/
def quarticOccurrenceSign (s:Fin 3):ℤ:=(s.val:ℤ)-1

def quarticOccurrenceWord {Key:Type*} [DecidableEq Key] (s:Fin 4→Fin 3) (letter:Fin 4→Key):Key→₀ℤ:=
  ∑i:Fin 4,Finsupp.single (letter i) (quarticOccurrenceSign (s i))

theorem quarticOccurrenceWord_support {Key:Type*} [DecidableEq Key] (s:Fin 4→Fin 3) (letter:Fin 4→Key) :
    (quarticOccurrenceWord s letter).support⊆Finset.univ.image letter := by
  classical
  intro a active
  by_contra absent
  have different(i:Fin 4):letter i≠a:=fun eqn=>absent (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eqn⟩)
  apply (Finsupp.mem_support_iff.mp active)
  simp [quarticOccurrenceWord,Finsupp.finsetSum_apply,Finsupp.single_apply,different]

/-- Every nonzero integer word of total multiplicity at most
four has an encoding using its original registered labels. Repetitions
are genuine occurrences. Zero padding uses a label already present. -/
theorem quarticOccurrenceWord_of_mass {Key:Type*} [DecidableEq Key] (m:Key→₀ℤ) (nz:m≠0)
    (mass:(∑a∈m.support,|(m a:ℝ)|)≤4) :
    ∃s:Fin 4→Fin 3,∃letter:Fin 4→Key,quarticOccurrenceWord s letter=m ∧
      ∀i,letter i∈m.support := by
  classical
  obtain ⟨base,inside⟩:=Finsupp.support_nonempty_iff.mpr nz
  let Occ:=Σa:↥m.support,Fin (m a.val).natAbs
  let card:=Fintype.card Occ
  let number:=Fintype.equivFin Occ
  have length:card≤4:=by
    have val:(card:ℝ)=∑a∈m.support,|(m a:ℝ)|:=by
      have count:card=∑a∈m.support,(m a).natAbs:=by
        change Fintype.card (Σa:↥m.support,Fin (m a.val).natAbs)=_
        simp only [Fintype.card_sigma,Fintype.card_fin]
        exact Finset.sum_coe_sort m.support (fun a=>(m a).natAbs)
      rw [count,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      have cast := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (m i))
      simpa only [Int.cast_natCast,Int.cast_abs] using cast
    exact_mod_cast (val.trans_le mass)
  let embed:Fin card ↪ Fin 4:=⟨Fin.castLE length,fun a b h=>
    Fin.ext (congrArg (fun t:Fin 4=>t.val) h)⟩
  let key (i:Fin 4):Key:=if h:i.val<card then (number.symm ⟨i.val,h⟩).1.val else base
  let signOf(a:Key):Fin 3:=if 0≤m a then 2 else 0
  let s (i:Fin 4):Fin 3:=if i.val<card then signOf (key i) else 1
  let term (x:Occ):Key→₀ℤ:=Finsupp.single x.1.val (quarticOccurrenceSign (signOf x.1.val))
  have encoded:quarticOccurrenceWord s key=∑b:Occ,term b:=by
    have atIndex (b:Fin card):Finsupp.single (key (embed b)) (quarticOccurrenceSign (s (embed b)))=
        term (number.symm b):=by
      have small:(embed b).val<card:=b.isLt
      have original:key (embed b)=(number.symm b).1.val:=by
        dsimp only [key]
        rw [dif_pos small]
        rfl
      change Finsupp.single (key (embed b))
        (quarticOccurrenceSign (if (embed b).val<card then signOf (key (embed b)) else 1))=_
      rw [if_pos small,original]
    have off (b:Fin 4) (_:b∈Finset.univ) (absent:b∉Finset.univ.map embed):
        Finsupp.single (key b) (quarticOccurrenceSign (s b))=0:=by
      have h:¬b.val<card:=fun hb=>absent
        (Finset.mem_map.mpr ⟨⟨b.val,hb⟩,Finset.mem_univ _,Fin.ext rfl⟩)
      simp [s,h,quarticOccurrenceSign]
    unfold quarticOccurrenceWord
    rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map embed)) off,Finset.sum_map]
    simp only [atIndex]
    exact number.symm.sum_comp term
  refine ⟨s,key,encoded.trans ?_,?_⟩
  · ext a
    rw [Finsupp.finsetSum_apply]
    simp only [term,Finsupp.single_apply]
    change (∑x:(Σb:↥m.support,Fin (m b.val).natAbs),
      if x.1.val=a then quarticOccurrenceSign (signOf x.1.val) else 0)=m a
    rw [Fintype.sum_sigma]
    by_cases ha:a∈m.support
    · let x:↥m.support:=⟨a,ha⟩
      rw [Finset.sum_eq_single x]
      · dsimp [x]
        simp only [if_pos rfl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        by_cases positive:0≤m a
        · simp [signOf,positive,quarticOccurrenceSign,Int.natCast_natAbs,abs_of_nonneg positive]
        · simp [signOf,positive,quarticOccurrenceSign,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge positive)]
      · intro b _ hn
        have ne:b.val≠a:=fun eqn=>hn (Subtype.ext eqn)
        simp [ne]
      · simp
    · have every(b:↥m.support):b.val≠a:=fun eqn=>ha (eqn ▸ b.property)
      simp [every,Finsupp.notMem_support_iff.mp ha]
  · intro i
    dsimp only [key]
    split_ifs <;> first | exact (number.symm _).1.property | exact inside

/-- The nominal mixed covector is the signed sum in the same physical
wavelengths as the registered word. At diagonal draws all occurrences of
one raw label use its one selected coordinate. -/
theorem quarticOccurrenceWord_read {Key V:Type*} [DecidableEq Key] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s:Fin 4→Fin 3) (letter:Fin 4→Key) (field:Key→V) :
    let m:=quarticOccurrenceWord s letter
    ∑a∈m.support,(m a:ℝ) • field a=∑i:Fin 4,((quarticOccurrenceSign (s i):ℤ):ℝ) • field (letter i) := by
  classical
  intro m
  have move:=congrArg (Finsupp.linearCombination ℤ field)
    (show m=∑i:Fin 4,Finsupp.single (letter i) (quarticOccurrenceSign (s i)) from rfl)
  rw [map_sum] at move
  simp only [Finsupp.linearCombination_single] at move
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Int.cast_smul_eq_zsmul] using move

/-- The one-label event is failure of the measured ordinary ratio.
For a mixed word only distinct surviving labels count as carriers. Its
determinant uses the actual material pencil at the designated reference.
The event still has the original four slots, including cancellations. -/
def registeredQuarticFailure {Key V S I:Type*} [DecidableEq Key] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (Θ:Key→Type*) (tensor:S≃ₗ[ℝ]SymmetricSquare V)
    (basis:QuarticStratumTest Key→I→StrongDual ℝ V) (rows:QuarticStratumTest Key→I→S)
    (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ V)
    (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ) (e:QuarticStratumTest Key)
    (ordinarySet:∀a,Set (Θ a):=fun a=>spectralFailure (ratio a) ordinary) :
    Set ((i:Fin 4)→Θ (e.2 i)) :=
  match e.1 with
  | none => {t|t 0∈ordinarySet (e.2 0)}
  | some s => {t| 2≤(quarticOccurrenceWord s e.2).support.card ∧
      |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑i:Fin 4,((quarticOccurrenceSign (s i):ℝ)*(fast e/wave (e.2 i))) •
          freq e (e.2 i) (t i))).det|≤mixed}

theorem registeredQuarticFailure_word {Key V S I:Type*} [DecidableEq Key] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (Θ:Key→Type*) (tensor:S≃ₗ[ℝ]SymmetricSquare V)
    (basis:QuarticStratumTest Key→I→StrongDual ℝ V) (rows:QuarticStratumTest Key→I→S)
    (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ V)
    (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ)
    (s:Fin 4→Fin 3) (letter:Fin 4→Key) (raw:∀a,Θ a) :
    let e:QuarticStratumTest Key:=(some s,letter)
    let m:=quarticOccurrenceWord s letter
    (fun i=>raw (letter i))∈registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ordinary mixed e ↔
      2≤m.support.card ∧ |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑l∈m.support,((m l:ℝ)*(fast e/wave l)) • freq e l (raw l))).det|≤mixed := by
  intro e m
  have identity:=quarticOccurrenceWord_read s letter (fun l=>(fast e/wave l) • freq e l (raw l))
  dsimp only at identity
  simp only [smul_smul] at identity
  change _ ∧ _ ↔ _ ∧ _
  rw [←identity]

/-- A deterministic set of local words for both physical grids. Ordinary
events have one named label, independently of the padding convention.
Every signed mixed occurrence has all four original leaves in the cluster. -/
noncomputable def registeredClusterTests {Key:Type*} [Fintype Key] [DecidableEq Key] (zone:Key→Finset Key) :
    Finset (QuarticStratumTest Key) := by
  classical
  exact Finset.univ.filter fun e =>
    (∀i j,e.2 j∈zone (e.2 i)) ∧
    match e.1 with
    | none => ∀i,e.2 i=e.2 0
    | some s => 2≤(quarticOccurrenceWord s e.2).support.card

theorem registeredClusterTests_complete {Key:Type*} [Fintype Key] [DecidableEq Key] (zone:Key→Finset Key)
    (m:Key→₀ℤ) (mixed:2≤m.support.card) (mass:(∑a∈m.support,|(m a:ℝ)|)≤4)
    (nearby:∀a∈m.support,∀b∈m.support,b∈zone a):
    ∃s:Fin 4→Fin 3,∃letter:Fin 4→Key,(some s,letter)∈registeredClusterTests zone ∧
      quarticOccurrenceWord s letter=m ∧ ∀i,letter i∈m.support := by
  classical
  have nz:m≠0:=by rintro rfl;simpa using mixed
  obtain ⟨s,letter,same,keep⟩:=quarticOccurrenceWord_of_mass m nz mass
  refine ⟨s,letter,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i j=>nearby _ (keep i) _ (keep j),?_⟩,
    same,keep⟩
  simpa only [same] using mixed



private def twoRawLabels {Key:Type*} [DecidableEq Key] (a b:Key) (ne:a≠b):
    Fin 2≃↥({a,b}:Finset Key) :=
  Equiv.ofBijective (Fin.cases (⟨a,by simp⟩:↥({a,b}:Finset Key))
    (fun _=>⟨b,by simp⟩)) (by
    constructor
    · intro i j eqn
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne (congrArg Subtype.val eqn)).elim |
        exact (ne (congrArg Subtype.val eqn).symm).elim
    · rintro ⟨x,hx⟩
      rcases Finset.mem_insert.mp hx with h|h
      · exact ⟨0,Subtype.ext h.symm⟩
      · exact ⟨1,Subtype.ext (Finset.mem_singleton.mp h).symm⟩)

private theorem two_raw_labels_law {Key:Type*} [DecidableEq Key] (X:Key→Type*) [∀a,MeasurableSpace (X a)]
    (μ:∀a,Measure (X a)) [∀a,IsFiniteMeasure (μ a)] (a b:Key) (ne:a≠b) :
    let S:Finset Key:={a,b}
    MeasurePreserving (fun f:(x:↥S)→X x.val=>
      (f ⟨a,by simp [S]⟩, f ⟨b,by simp [S]⟩))
      (Measure.pi (fun x:↥S=>μ x.val)) ((μ a).prod (μ b)) := by
  intro S
  let name:Fin 2≃↥S:=twoRawLabels a b ne
  let Y:=fun j:↥S=>X j.val
  let reindex:=MeasurableEquiv.piCongrLeft Y name
  have h₁:=measurePreserving_piCongrLeft (fun i:↥S=>μ i.val) name
  have h₂:=measurePreserving_piFinTwo (fun i:Fin 2=>μ (name i).val)
  have read (f:(x:↥S)→X x.val) (k:Fin 2):reindex.symm f k=f (name k):=by
    have value:=MeasurableEquiv.piCongrLeft_apply_apply name (reindex.symm f) k
    change reindex (reindex.symm f) (name k)=_ at value
    rw [reindex.apply_symm_apply] at value
    exact value.symm
  have exactRead:(fun f:(x:↥S)→X x.val=>(f ⟨a,by simp [S]⟩,f ⟨b,by simp [S]⟩))=
      (MeasurableEquiv.piFinTwo (fun j:Fin 2=>Y (name j))) ∘ reindex.symm := by
    funext f
    exact Prod.ext (read f 0).symm (read f 1).symm
  rw [exactRead]
  exact h₂.comp (h₁.symm reindex)

private theorem registered_pencil_smooth {V I S₀:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (tensor:S₀≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S₀) :
    ContDiff ℝ ∞ (fun ξ => (nativeRegisteredPencilMatrix tensor basis rows ξ).det) := by
  have entry (i l:I) : ContDiff ℝ ∞
      (fun ξ => nativeRegisteredPencilMatrix tensor basis rows ξ i l) := by
    let col : S₀ →L[ℝ] V := contractionKernelCovectorOperator tensor.toLinearMap (basis l)
    change ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ (col (rows i)))
    exact (contDiff_id : ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ)).clm_apply contDiff_const
  simp only [Matrix.det_apply']
  fun_prop

private theorem registered_pair_raw_section {Key V I S₀:Type*} [Fintype Key] [DecidableEq Key]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (Θ:Key→Type*) [∀a,MeasurableSpace (Θ a)] (μ:∀a,Measure (Θ a)) [∀a,IsFiniteMeasure (μ a)]
    (U:∀a,Set (Θ a)) (openU:∀a,MeasurableSet (U a)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀a,(reserve:ℝ≥0∞)≤μ a (U a))
    (tensor:S₀≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S₀)
    (m:Key→₀ℤ) (c:Key→ℝ) (freq:∀a,Θ a→StrongDual ℝ V) (meas:∀a,Measurable (freq a))
    (a b:Key) (ha:a∈m.support) (hb:b∈m.support) (ne:a≠b) (tol:ℝ) (cost:ℝ≥0)
    (pair:∀shift:StrongDual ℝ V,((μ a).prod (μ b)).real {p:Θ a×Θ b |
      |(nativeRegisteredPencilMatrix tensor basis rows (shift+c a • freq a p.1+c b • freq b p.2)).det|≤tol}
        ≤cost) :
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→Θ i))
    (Measure.pi law).real {v|(abs (nativeRegisteredPencilMatrix tensor basis rows
      (∑i∈m.support,c i • freq i (v i).val)).det)≤tol}≤(cost:ℝ)/(reserve:ℝ)^2 := by
  classical
  intro law
  let p:=fun ξ=>(nativeRegisteredPencilMatrix tensor basis rows ξ).det
  have smooth:ContDiff ℝ ∞ p:=registered_pencil_smooth tensor basis rows
  let bad:Set ((i:Key)→Θ i):={v | |p (∑i∈m.support,c i • freq i (v i))|≤tol}
  have measurableBad:MeasurableSet bad:=by
    apply measurableSet_le _ measurable_const
    apply continuous_abs.measurable.comp
    exact smooth.continuous.measurable.comp (Finset.measurable_sum _ (fun i _=>
      (meas i).comp (measurable_pi_apply i) |>.const_smul (c i)))
  let S:Finset Key:={a,b}
  let e:=MeasurableEquiv.piEquivPiSubtypeProd Θ (·∈S)
  have res:=actual_raw_strata_sections Θ μ U openU reserve rp floor S bad measurableBad cost
  have card:S.card=2:=by simp [S,ne]
  rw [card] at res
  apply res
  dsimp only
  intro y
  let tail:= (m.support.erase a).erase b
  have irrelevant(i:Key)(hi:i∈tail):i∉S:=by
    have del:=Finset.mem_erase.mp hi
    have old:=Finset.mem_erase.mp del.2
    simp [S,del.1,old.1]
  let shift:=∑i∈tail.attach,c i.val • freq i.val (y ⟨i.val,irrelevant _ i.property⟩).val
  let read:=fun x:(i:↥S)→Θ i.val=>(x ⟨a,by simp [S]⟩,x ⟨b,by simp [S]⟩)
  let tested:Set (Θ a×Θ b):={z | |p (shift+c a • freq a z.1+c b • freq b z.2)|≤tol}
  have tm:MeasurableSet tested:=by
    apply measurableSet_le _ measurable_const
    exact continuous_abs.measurable.comp (smooth.continuous.measurable.comp
      ((measurable_const.add (((meas a).comp measurable_fst).const_smul (c a))).add
         (((meas b).comp measurable_snd).const_smul (c b))))
  have coordinates (x:(i:↥S)→Θ i.val):
      (∑i∈m.support,c i • freq i ((e.symm (x,fun i=>(y i).val)) i))=
        shift+c a • freq a (read x).1+c b • freq b (read x).2:=by
    let f:=fun i=>c i • freq i ((e.symm (x,fun i=>(y i).val)) i)
    have ha':a∈S:=by simp [S]
    have hb':b∈S:=by simp [S]
    have haRead:f a=c a • freq a (read x).1:=by
      simp [f,e,read,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,ha']
    have hbRead:f b=c b • freq b (read x).2:=by
      simp [f,e,read,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,hb']
    have ht:(∑i∈tail,f i)=shift:=by
      rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro i _
      simp [f,e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,irrelevant i.val i.property]
    have hba:b∈m.support.erase a:=Finset.mem_erase.mpr ⟨ne.symm,hb⟩
    have s₀:=Finset.sum_erase_add _ f ha
    have s₁:=Finset.sum_erase_add _ f hba
    change (∑i∈m.support,f i)=_
    rw [←s₀,←s₁]
    change (∑i∈tail,f i)+f b+f a=_
    rw [ht,haRead,hbRead];abel
  have same:{x:(i:↥S)→Θ i.val | e.symm (x,fun i=>(y i).val)∈bad}=read ⁻¹' tested:=by
    ext x
    change |p _|≤tol ↔ |p _|≤tol
    rw [coordinates x]
  have pres:=two_raw_labels_law Θ μ a b ne
  rw [same,MeasureTheory.measureReal_def,←Measure.map_apply pres.measurable tm,pres.map_eq]
  exact pair shift



private theorem registered_single_raw_section {Key:Type*} [Fintype Key] [DecidableEq Key]
    (Θ:Key→Type*) [∀a,MeasurableSpace (Θ a)] (μ:∀a,Measure (Θ a)) [∀a,IsFiniteMeasure (μ a)]
    (U:∀a,Set (Θ a)) (opened:∀a,MeasurableSet (U a)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀a,(reserve:ℝ≥0∞)≤μ a (U a)) (a:Key) (B:Set (Θ a)) (meas:MeasurableSet B)
    (cost:ℝ≥0) (unrestricted:(μ a).real B≤cost):
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→Θ i))
    (Measure.pi law).real {x|(x a).val∈B}≤(cost:ℝ)/reserve := by
  classical
  intro law
  let S:Finset Key:={a}
  letI singleton:Unique ↥S:=⟨⟨⟨a,Finset.mem_singleton_self a⟩⟩,fun i=>Subtype.ext
    (Finset.mem_singleton.mp i.property)⟩
  let allBad:=Function.eval a ⁻¹' B
  have hm:MeasurableSet allBad:=(measurable_pi_apply a) meas
  have bound:=actual_raw_strata_sections Θ μ U opened reserve rp floor S allBad hm cost
  have card:S.card=1:=Finset.card_singleton _
  rw [card,pow_one] at bound
  apply bound
  dsimp only
  intro y
  let read:=MeasurableEquiv.piUnique (fun i:↥S=>Θ i.val)
  have pres:=measurePreserving_piUnique (fun i:↥S=>μ i.val)
  have same:{x:(i:↥S)→Θ i.val | (MeasurableEquiv.piEquivPiSubtypeProd Θ (·∈S)).symm
      (x,fun j=>(y j).val)∈allBad}=read ⁻¹' B:=by
    ext x
    simp [allBad,Function.eval,MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd,read,MeasurableEquiv.piUnique,Equiv.piUnique,S,singleton,default] <;>
      rfl
  rw [same,measureReal_def,←Measure.map_apply pres.measurable meas,pres.map_eq]
  exact unrestricted

/-- The marginals needed by the local lemma come from the ordinary raw
sheet and two different surviving labels. All the other coordinates keep
their normalized moment-stratum laws. -/
theorem registered_quartic_test_prices {Key V I S₀:Type*} [Fintype Key] [DecidableEq Key]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (Θ:Key→Type*) [∀a,MeasurableSpace (Θ a)] (μ:∀a,Measure (Θ a)) [∀a,IsFiniteMeasure (μ a)]
    (U:∀a,Set (Θ a)) (opened:∀a,MeasurableSet (U a)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀a,(reserve:ℝ≥0∞)≤μ a (U a))
    (tensor:S₀≃ₗ[ℝ]SymmetricSquare V) (basis:QuarticStratumTest Key→I→StrongDual ℝ V)
    (rows:QuarticStratumTest Key→I→S₀) (ratio:∀a,Θ a→ℝ)
    (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ V)
    (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ord tol:ℝ) (zone:Key→Finset Key)
    (mf:∀e a,Measurable (freq e a))
    (single pair:ℝ≥0) (ordinary:∀a,(μ a).real (spectralFailure (ratio a) ord)≤single)
    (mixed:∀(s:Fin 4→Fin 3)(letters:Fin 4→Key), (some s,letters)∈registeredClusterTests zone →
      let e:QuarticStratumTest Key:=(some s,letters)
      let m:=quarticOccurrenceWord s letters
      let c:=fun i=>(m i:ℝ)*(fast e/wave i)
      ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ V,
        ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
          (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤tol}≤pair) :
    let law:=fun i=>samplingProbability ((μ i).comap ((↑):U i→Θ i))
    let bad:=fun e:QuarticStratumTest Key=> (fun x:(i:Fin 4)→↥(U (e.2 i))=>fun i=>(x i).val) ⁻¹'
      registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ord tol e
        (fun a=>toMeasurable (μ a) (spectralFailure (ratio a) ord))
    (∀e,MeasurableSet (bad e)) ∧ ∀e∈registeredClusterTests zone,
      (Measure.pi law).real {draw|(fun i=>draw (e.2 i))∈bad e} ≤ (single:ℝ)/reserve+(pair:ℝ)/(reserve:ℝ)^2 := by
  classical
  intro law bad
  have smooth(e:QuarticStratumTest Key):_root_.ContDiff ℝ (⊤:ℕ∞ω) (fun ξ=>(nativeRegisteredPencilMatrix
      tensor (basis e) (rows e) ξ).det):=registered_pencil_smooth tensor (basis e) (rows e)
  constructor
  · rintro ⟨tag,letters⟩
    cases tag with
    | none => exact (measurable_subtype_coe.comp (measurable_pi_apply 0)) (measurableSet_toMeasurable _ _)
    | some s =>
      let e:QuarticStratumTest Key:=(some s,letters)
      change MeasurableSet {v:(i:Fin 4)→↥(U (letters i)) | _ ∧ _}
      by_cases enough:2≤(quarticOccurrenceWord s letters).support.card
      · simp only [enough,true_and]
        apply measurableSet_le _ measurable_const
        have coordinate (i:Fin 4) : Measurable
            (fun draw : (j:Fin 4) → ↥(U (letters j)) => (draw i).val) :=
          measurable_subtype_coe.comp (measurable_pi_apply i)
        have summand (i:Fin 4) : Measurable
            (fun draw : (j:Fin 4) → ↥(U (letters j)) =>
              ((quarticOccurrenceSign (s i):ℝ)*(fast e/wave (letters i))) •
                freq e (letters i) (draw i).val) :=
          ((mf e (letters i)).comp (coordinate i)).const_smul
            ((quarticOccurrenceSign (s i):ℝ)*(fast e/wave (letters i)))
        exact continuous_abs.measurable.comp ((smooth e).continuous.measurable.comp
          (Finset.measurable_sum _ (fun i _=>summand i)))
      · simp [enough]
  · rintro ⟨tag,letters⟩ inside
    cases tag with
    | none =>
      have price:(μ (letters 0)).real (toMeasurable (μ (letters 0)) (spectralFailure (ratio (letters 0)) ord))≤single:=by
        simpa only [measureReal_def,measure_toMeasurable] using ordinary (letters 0)
      exact (registered_single_raw_section Θ μ U opened reserve rp floor (letters 0) _
        (measurableSet_toMeasurable _ _) single price).trans (le_add_of_nonneg_right
          (div_nonneg pair.property (sq_nonneg _)))
    | some s =>
      let e:QuarticStratumTest Key:=(some s,letters)
      let m:=quarticOccurrenceWord s letters
      let c:=fun i=>(m i:ℝ)*(fast e/wave i)
      obtain ⟨a,ha,b,hb,ne,price⟩:=mixed s letters inside
      have charged:=registered_pair_raw_section Θ μ U opened reserve rp floor tensor (basis e) (rows e)
        m c (freq e) (mf e) a b ha hb ne tol pair price
      have subset:{x:(i:Key)→↥(U i) | (fun l=>x (letters l))∈bad e} ⊆
          {x | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑l∈m.support,c l • freq e l (x l).val)).det|≤tol}:=by
        intro x hit
        exact ((registeredQuarticFailure_word Θ tensor basis rows ratio freq wave fast ord tol s letters
          (fun i=>(x i).val)).mp hit).2
      have finite (i:Key):IsFiniteMeasure ((μ i).comap ((↑):U i→Θ i)):=by
        constructor
        rw [comap_subtype_coe_apply (opened i) _ univ]
        exact measure_lt_top _ _
      letI (i:Key):IsProbabilityMeasure (law i):=by
        letI:=finite i
        apply samplingProbability_univ
        rw [comap_subtype_coe_apply (opened i) _ univ]
        simpa using ((show (0:ℝ≥0∞)<reserve by exact_mod_cast rp).trans_le (floor i)).ne'
      exact (measureReal_mono subset).trans (charged.trans
        (le_add_of_nonneg_left (div_nonneg single.property reserve.property)))

#print axioms quarticOccurrenceWord_support
#print axioms quarticOccurrenceWord_of_mass
#print axioms quarticOccurrenceWord_read
#print axioms registeredQuarticFailure_word
#print axioms registeredClusterTests_complete
#print axioms registered_quartic_test_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
