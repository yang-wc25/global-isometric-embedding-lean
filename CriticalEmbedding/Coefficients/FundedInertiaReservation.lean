import CriticalEmbedding.Coefficients.RealInertiaElection
import CriticalEmbedding.Coefficients.PhysicalBaselineRelations
import CriticalEmbedding.Coefficients.RewrittenIntegerWindow
import CriticalEmbedding.Coefficients.PrescribedMetricIntegerTransfer
import CriticalEmbedding.Coefficients.RewrittenLiveRows

/-!
# Reserving the real inertia batches in the funded ordinary positions

The diagonal of a symmetric pair is a singleton generator. An off-diagonal
pair is one further position of the same funded table. The other ordinary
positions remain independent, and a deletion is charged once to the physical
position where it occurs.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FundedInertia

open Function Set Manifold QuadraticMap CriticalEmbedding.Incidence
  Incidence.FundedInventory Incidence.FundedGraph Incidence.SharpBaseline Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

abbrev Slot (t : ℕ) := Bool × Sym2 (Fin t)
abbrev Gen (t : ℕ) := Fin (2*t)

private theorem slot_card (t : ℕ) : Fintype.card (Slot t) = 2*(t+1).choose 2 := by
  simp only [Slot,Fintype.card_prod,Fintype.card_bool,Sym2.card,Fintype.card_fin]

private def order (t : ℕ) : Gen t ≃ Bool × Fin t :=
  Fintype.equivOfCardEq (by simp [Gen])

private def inBatch {t : ℕ} (b : Bool) : Fin t ↪ Gen t :=
  ⟨fun i => (order t).symm (b,i), fun _ _ h => congrArg Prod.snd ((order t).symm.injective h)⟩

private def diagonal (t : ℕ) : Gen t ↪ Slot t where
  toFun i := ((order t i).1,Sym2.diag (order t i).2)
  inj' := by
    intro i j h
    exact (order t).injective (Prod.ext (congrArg (fun s : Slot t => s.1) h)
      (Sym2.diag_injective (congrArg (fun s : Slot t => s.2) h)))

private def batchPair {t : ℕ} (i j : Gen t) : Slot t :=
  ((order t i).1,Sym2.mk (order t i).2 (order t j).2)

def generators {t : ℕ} (s : Slot t) : Finset (Gen t) :=
  s.2.toFinset.map (inBatch s.1)

theorem generators_card {t : ℕ} (s : Slot t) : (generators s).card ≤ 2 := by
  rw [generators,Finset.card_map,Sym2.card_toFinset]
  split <;> decide

private theorem generators_diagonal {t : ℕ} (i : Gen t) :
    generators (diagonal t i) = {i} := by
  simp [generators,diagonal,Sym2.diag,Sym2.toFinset_mk_eq,inBatch]

private theorem generators_pair {t : ℕ} (i j : Gen t) (h : (order t i).1 = (order t j).1) :
    generators (batchPair i j) = {i,j} := by
  have hj : ((order t i).1,(order t j).2) = order t j := Prod.ext h rfl
  simp [generators,batchPair,Sym2.toFinset_mk_eq,inBatch,hj]

private theorem twice_triangle (n : ℕ) : 2*(n+1).choose 2 = (n+1)*n := by
  have h := Nat.add_one_mul_choose_eq n 1
  simp only [Nat.choose_one_right] at h
  change (n+1)*n = (n+1).choose 2*2 at h
  omega

/-- A single absolute bound pays for both batches, the full funded complement
of the ordinary positions, and every deletion of at most (C(\sqrt n+1))
actual held positions. -/
def reservationThreshold (C : ℕ) : ℕ := (inertiaSquareRootReserve (2*(7000022+C))).choose

theorem funded_batch_bill {n q C : ℕ} {I₀ : Type*} [Fintype I₀] (hn : 0 < n)
    (htail : reservationThreshold C ≤ n) (hq : q = (n-1).choose 2)
    (name : Fin q ≃ FullPositions n hn I₀) :
    49*n^2 + 200*Fintype.card (Slot (n/2)) + 200*(C*(Nat.sqrt n+1)) ≤
      200*Fintype.card I₀ := by
  let S := Nat.sqrt n+1
  have hfund := released_ordinary hn hq name
  simp only [ordinarySlots,Finset.card_map,Finset.card_univ] at hfund
  have htail' := (inertiaSquareRootReserve (2*(7000022+C))).choose_spec n htail
    ((2*(7000022+C))*S) le_rfl
  have hsmall : 200*((7000022+C)*S) ≤ n := by
    rw [show (2*(7000022+C))*S = 2*((7000022+C)*S) by ring] at htail'
    omega
  have hcharge := Nat.mul_le_mul_right n hsmall
  have hdel : C*S ≤ C*S*n := by
    exact (Nat.mul_one (C*S)).symm.le.trans (Nat.mul_le_mul_left _ hn)
  have hh : 2*(n/2) ≤ n := by omega
  have hsq := Nat.mul_le_mul hh hh
  have hlarge := twice_triangle n
  have hhld := twice_triangle (n/2)
  rw [slot_card]
  change (n+1).choose 2 ≤ Fintype.card I₀ + 7000022*n*S at hfund
  change 49*n^2 + 200*(2*(n/2+1).choose 2) + 200*(C*S) ≤ 200*Fintype.card I₀
  nlinarith only [hfund,hlarge,hhld,hcharge,hdel,hh,hsq]

section Deletions

variable {B J : Type*} [Fintype B] {t q : ℕ}

/-- Restriction of the original numbered deletion to a list of distinct positions. -/
def erasedPreimage (idx : B ↪ Fin q) (d : Finset (Fin q)) : Finset B :=
  Finset.univ.filter fun i => idx i ∈ d

private theorem erasedPreimage_le (idx : B ↪ Fin q) (d : Finset (Fin q)) :
    (erasedPreimage idx d).card ≤ d.card := by
  rw [← Finset.card_map (f := idx)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hi
  exact (Finset.mem_filter.mp hb).2

/-- Physical independent ordinary rows surviving both reservations and this deletion. -/
def remaining (slots : Slot t ↪ B) (idx : B ↪ Fin q) (d : Finset (Fin q)) : Finset B :=
  (Finset.univ \ Finset.univ.map slots) \ erasedPreimage idx d

private theorem remaining_budget (slots : Slot t ↪ B) (idx : B ↪ Fin q) (d : Finset (Fin q)) :
    Fintype.card B ≤ (remaining slots idx d).card + Fintype.card (Slot t) + d.card := by
  have h₁ : (Finset.univ : Finset B).card ≤
      (Finset.univ \ Finset.univ.map slots).card + (Finset.univ.map slots).card :=
    Finset.card_le_card_sdiff_add_card
  have h₂ : (Finset.univ \ Finset.univ.map slots).card ≤
      (remaining slots idx d).card + (erasedPreimage idx d).card :=
    Finset.card_le_card_sdiff_add_card
  have h₃ := erasedPreimage_le idx d
  simp only [Finset.card_univ,Finset.card_map] at h₁
  omega

private def erasedGenerators (slots : Slot t ↪ B) (idx : B ↪ Fin q) (d : Finset (Fin q)) :
    Finset (Finset (Gen t)) := (erasedPreimage (slots.trans idx) d).image generators

private theorem erasedGenerators_le (slots : Slot t ↪ B) (idx : B ↪ Fin q) (d : Finset (Fin q)) :
    (erasedGenerators slots idx d).card ≤ d.card :=
  Finset.card_image_le.trans (erasedPreimage_le (slots.trans idx) d)

private theorem erasedGenerators_size (slots : Slot t ↪ B) (idx : B ↪ Fin q) (d : Finset (Fin q))
    (s : Finset (Gen t)) (hs : s ∈ erasedGenerators slots idx d) : s.card ≤ 2 := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hs
  exact generators_card g

private theorem surviving_generator (slots : Slot t ↪ B) (idx : B ↪ Fin q) (d : Finset (Fin q))
    (s : Slot t) (hs : generators s ∉ erasedGenerators slots idx d) : idx (slots s) ∉ d := by
  intro he
  exact hs (Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩)

private theorem remaining_outside (slots : Slot t ↪ B) (idx : B ↪ Fin q) (d : Finset (Fin q))
    (i : remaining slots idx d) : i.val ∉ Set.range slots ∧ idx i.val ∉ d := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp i.property
  refine ⟨?_,fun h => h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  rintro ⟨s,hs⟩
  exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_map.mpr ⟨s,Finset.mem_univ _,hs⟩)

end Deletions

/-- Only ordinary names of the actual funded order are available for the
reservation. The remaining count is uniform over the numbered deletion. -/
theorem reserve_funded_batches {n q C : ℕ} {I₀ : Type*} [Fintype I₀]
    (hn : 0 < n) (htail : reservationThreshold C ≤ n) (hq : q = (n-1).choose 2)
    (name : Fin q ≃ FullPositions n hn I₀) :
    ∃ slots : Slot (n/2) ↪ I₀, ∀ d : Finset (Fin q), d.card ≤ C*(Nat.sqrt n+1) →
      49*n^2 ≤ 200*(remaining slots (ordinarySlot name) d).card := by
  have hb := funded_batch_bill hn htail hq name
  have hfit : Fintype.card (Slot (n/2)) ≤ Fintype.card I₀ := by omega
  obtain ⟨slots⟩ := Function.Embedding.nonempty_of_card_le hfit
  refine ⟨slots,?_⟩
  intro d hd
  have hr := remaining_budget slots (ordinarySlot name) d
  omega

section Repack

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [Fintype N]
  (A : FiniteJetAtlas I M) {t : ℕ}

/-- Only the named coordinates of the original parameter are rewritten.
The chart atlas, scalar slots and ambient parameter space are fixed. -/
def repack (slots : Slot t ↪ N) (seed : FiniteJetParameters A N) : FiniteJetParameters A N :=
  fun c => Function.extend slots
    (fun s => ∑ j ∈ generators s, seed c (slots (diagonal t j))) (seed c)

private theorem finiteJet_congr_row (v w : FiniteJetParameters A N) (i j : N)
    (h : ∀ c, v c i = w c j) : finiteJetField A v i = finiteJetField A w j := by
  funext x
  unfold finiteJetField
  apply Finset.sum_congr rfl
  intro c _
  rw [h c]

theorem repack_outside (slots : Slot t ↪ N) (seed : FiniteJetParameters A N)
    (i : N) (hi : i ∉ Set.range slots) :
    finiteJetField A (repack A slots seed) i = finiteJetField A seed i := by
  apply finiteJet_congr_row
  intro c
  exact Function.extend_apply' _ _ i hi

theorem repack_diagonal (slots : Slot t ↪ N) (seed : FiniteJetParameters A N) (i : Gen t) :
    finiteJetField A (repack A slots seed) (slots (diagonal t i)) =
      finiteJetField A seed (slots (diagonal t i)) := by
  apply finiteJet_congr_row
  intro c
  simp only [repack,slots.injective.extend_apply,generators_diagonal,Finset.sum_singleton]

theorem repack_pair (slots : Slot t ↪ N) (seed : FiniteJetParameters A N) (i j : Gen t)
    (hne : i ≠ j) (hb : (order t i).1 = (order t j).1) :
    finiteJetField A (repack A slots seed) (slots (batchPair i j)) =
      finiteJetField A seed (slots (diagonal t i)) + finiteJetField A seed (slots (diagonal t j)) := by
  let a := slots (diagonal t i)
  let b := slots (diagonal t j)
  let s := slots (batchPair i j)
  let u : FiniteJetParameters A N := fun c _ => seed c a
  let v : FiniteJetParameters A N := fun c _ => seed c b
  have heq : finiteJetField A (repack A slots seed) s = finiteJetField A (u+v) s := by
    apply finiteJet_congr_row
    intro c
    change Function.extend slots _ (seed c) (slots (batchPair i j)) = seed c a + seed c b
    rw [slots.injective.extend_apply,generators_pair i j hb]
    simp [a,b,hne]
  have hu := finiteJet_congr_row A u seed s a (fun _ => rfl)
  have hv := finiteJet_congr_row A v seed s b (fun _ => rfl)
  rw [heq,← hu,← hv]
  simpa only [one_smul] using finiteJetField_parameter_line A u v 1 s

end Repack

section Election

variable {n q C : ℕ} {I₀ E H M N : Type*} [Fintype I₀] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- Intrinsic inertia on the surviving physical ordinary slots of the funded
table, for every allowed deletion and every nonzero cotangent quadratic form. -/
def ordinaryInertia (hn : 0 < n) (name : Fin q ≃ FullPositions n hn I₀)
    (field : I₀ → M → ℝ) (k m : ℕ) : Prop :=
  ∀ (d : Finset (Fin q)), d.card ≤ m → ∀ (x : M)
    (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ)), Q ≠ 0 →
    (∀ i, ordinarySlot name i ∉ d → Q (mvfderiv I (field i) x) = 0) →
    k ≤ sigPos Q ∧ k ≤ sigNeg Q

def fundedInertiaThreshold (C : ℕ) : ℕ :=
  max (reservationThreshold C) (max 1000 (inertiaSquareRootReserve C).choose)

private theorem indices_from_reserve {n j r m p k : ℕ}
    (span : 2*(n/2) ≤ j + Nat.sqrt n) (rank : 7*n/25 < r)
    (budget : 80*(1+(Nat.sqrt n+1)+2*m) ≤ n)
    (pos : r+j ≤ n+2*m+2*p) (neg : r+j ≤ n+2*m+2*k) :
    n/8 ≤ p ∧ n/8 ≤ k := by omega

/-- In the homogeneous part of the given full atlas spray, choose genuine
ordinary coordinates for the two batches and assign their off-diagonal
rows. At this parameter, annihilation is tested solely on actual surviving
rows. No provisional pair equation occurs in the conclusion. -/
theorem elect_funded_homogeneous (hn : 0 < n) (htail : fundedInertiaThreshold C ≤ n)
    (hq : q = (n-1).choose 2) (name : Fin q ≃ FullPositions n hn I₀) (ord : I₀ ↪ N)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n) :
    ∃ v : FiniteJetParameters A N, ordinaryInertia (I := I) hn name
      (fun i => finiteJetField A v (ord i)) (n/8) (C*(Nat.sqrt n+1)) := by
  classical
  let m := C*(Nat.sqrt n+1)
  let D := {d : Finset (Fin q) // d.card ≤ m}
  obtain ⟨slots,hslots⟩ := reserve_funded_batches hn ((le_max_left _ _).trans htail) hq name
  let pos := ordinarySlot name
  let read := slots.trans ord
  let joint := (diagonal (n/2)).trans read
  let color := fun i => (order (n/2) i).1
  let kept (d : D) := remaining slots pos d.val
  let cnt (d : D) := Fintype.card ↥(kept d)
  let unindex (d : D) := (Fintype.equivFin ↥(kept d)).symm
  let live (d : D) : Fin (cnt d) ↪ N :=
    ((unindex d).toEmbedding.trans (Function.Embedding.subtype _)).trans ord
  let erased (d : D) := erasedGenerators slots pos d.val
  have hcnt (d : D) : 49*n^2 ≤ 200*cnt d := by
    simpa only [cnt,Fintype.card_coe] using hslots d.val d.property
  have herased (d : D) : (erased d).card ≤ m :=
    (erasedGenerators_le slots pos d.val).trans d.property
  have hsize (d : D) (s) (hs : s ∈ erased d) : s.card ≤ 2 :=
    erasedGenerators_size slots pos d.val s hs
  let zeroField : N → M → ℝ := fun _ _ => 0
  have bound : max 1000 (inertiaSquareRootReserve C).choose ≤ n := (le_max_right _ _).trans htail
  obtain ⟨v,_,good⟩ := electMaterialInertiaReserve A zeroField (fun _ => contMDiff_const) b hdim joint
    cnt live ((le_max_left _ _).trans bound) hcnt Set.univ isOpen_univ ⟨0,Set.mem_univ _⟩
  have hz (i : N) : affineGlobalField A zeroField v i = finiteJetField A v i := by
    funext x
    exact zero_add _
  let w := repack A read v
  refine ⟨w,?_⟩
  intro del hdel x Q hQ hkill
  let d : D := ⟨del,hdel⟩
  have usingField (i : I₀) (hi : pos i ∉ del) :
      Q (mvfderiv I (finiteJetField A w (ord i)) x) = 0 := hkill i hi
  let first := fun i => mvfderiv I (affineGlobalField A zeroField v (joint i)) x
  obtain ⟨span,exclude⟩ := good x
  have budget := (inertiaSquareRootReserve C).choose_spec n ((le_max_right _ _).trans bound)
    (erased d).card (herased d)
  have dim : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ)=n := by
    obtain ⟨c,hc,_⟩ := A.covers x
    exact (cotangentFrameCoordinates (chart_tangent_equiv hc).choose b).finrank_eq.trans (by simp)
  have finish (ordKill : ∀ i,Q (mvfderiv I (affineGlobalField A zeroField v (live d i)) x)=0)
      (single : ∀ i,({i} : Finset _) ∉ erased d → Q (first i)=0)
      (pair : ∀ i j,i≠j → color i=color j → ({i,j} : Finset _) ∉ erased d → Q (first i+first j)=0) :
      n/8 ≤ sigPos Q ∧ n/8 ≤ sigNeg Q := by
    obtain ⟨posBound,negBound⟩ := erasedBatches_rank_and_inertia Q color first (erased d) (hsize d) single pair
    rw [dim] at posBound negBound
    exact indices_from_reserve span (exclude d Q hQ ordKill) budget posBound negBound
  apply finish
  · intro i
    let j := unindex d i
    have hj := remaining_outside slots pos del j
    have hout : ord j.val ∉ Set.range read := by
      rintro ⟨s,hs⟩
      exact hj.1 ⟨s,ord.injective hs⟩
    change Q (mvfderiv I (affineGlobalField A zeroField v (ord j.val)) x) = 0
    rw [hz,← repack_outside A read v (ord j.val) hout]
    exact usingField j.val hj.2
  · intro i hi
    have hs : generators (diagonal (n/2) i) ∉ erased d := by rwa [generators_diagonal]
    have keptSingle := surviving_generator slots pos del (diagonal (n/2) i) hs
    change Q (mvfderiv I (affineGlobalField A zeroField v (read (diagonal (n/2) i))) x) = 0
    rw [hz,← repack_diagonal A read v i]
    exact usingField _ keptSingle
  · intro i j hne hb hi
    have hs : generators (batchPair i j) ∉ erased d := by rwa [generators_pair i j hb]
    have keptPair := surviving_generator slots pos del (batchPair i j) hs
    have hactual := usingField _ keptPair
    change Q (mvfderiv I (finiteJetField A (repack A read v) (read (batchPair i j))) x) = 0 at hactual
    rw [repack_pair A read v i j hne hb,
      mvfderiv_add ((finiteJetField_contMDiff A v _).mdifferentiableAt (by simp))
        ((finiteJetField_contMDiff A v _).mdifferentiableAt (by simp))] at hactual
    change Q (mvfderiv I (affineGlobalField A zeroField v (joint i)) x +
      mvfderiv I (affineGlobalField A zeroField v (joint j)) x) = 0
    simp only [hz, joint, Function.Embedding.trans_apply]
    exact hactual

end Election

section UnitForms

/-- The finite-dimensional coordinate model for real cotangent forms. -/
private theorem finiteForms (n : ℕ) : FiniteDimensional ℝ (QuadraticForm ℝ (Fin n → ℝ)) := by
  let L : QuadraticForm ℝ (Fin n → ℝ) →ₗ[ℝ] LinearMap.BilinForm ℝ (Fin n → ℝ) :=
    { toFun := QuadraticMap.polarBilin
      map_add' := by intro P Q; ext u v; exact QuadraticMap.polar_add _ _ _ _
      map_smul' := by intro r Q; ext u v; exact QuadraticMap.polar_smul _ _ _ _ }
  have inj : Function.Injective L := by
    intro Q R eq
    exact QuadraticMap.polarBilin_injective (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0))
      (show Q.polarBilin=R.polarBilin from eq)
  let finite := Module.Finite.of_injective (f := L) inj
  exact finite

private def formCoordinates (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) ≃ₗ[ℝ]
    (Fin (Module.finrank ℝ (QuadraticForm ℝ (Fin n → ℝ))) → ℝ) := by
  letI := finiteForms n
  exact (Module.finBasis ℝ (QuadraticForm ℝ (Fin n → ℝ))).equivFun

private theorem continuous_model_form {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ)) : Continuous Q := by
  let b := Pi.basisFun ℝ (Fin n)
  let P := polarCoordinateMatrix b Q
  have eq (u : Fin n → ℝ) : Q u = (1/2 : ℝ)*coordinateStress n P u u := by
    have h := polarCoordinateMatrix_reading b Q u u
    simp only [b,Pi.basisFun_equivFun,LinearEquiv.refl_apply,QuadraticMap.polarBilin_apply_apply,
      Q.polar_self,two_smul] at h
    change Q u = (1/2 : ℝ)*coordinateStress n (polarCoordinateMatrix b Q) u u
    linarith
  have hc : Continuous (fun u : Fin n → ℝ => (1/2 : ℝ)*coordinateStress n P u u) :=
    continuous_const.mul ((coordinateStress n P).continuous.clm_apply continuous_id)
  exact hc.congr (fun u => (eq u).symm)

private theorem continuous_model_evaluation (n : ℕ) :
    Continuous (fun z : (Fin (Module.finrank ℝ (QuadraticForm ℝ (Fin n → ℝ))) → ℝ) × (Fin n → ℝ) =>
      (formCoordinates n).symm z.1 z.2) := by
  let idx := Fin (Module.finrank ℝ (QuadraticForm ℝ (Fin n → ℝ)))
  let atom (j : idx) := (formCoordinates n).symm (Pi.single j (1 : ℝ))
  have eq (v : idx → ℝ) : (formCoordinates n).symm v = ∑ j, v j • atom j := by
    apply (formCoordinates n).injective
    simp only [LinearEquiv.apply_symm_apply,map_sum,map_smul,atom]
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [h,Ne.symm h]
    · simp
  have h : Continuous (fun (z : (idx → ℝ) × (Fin n → ℝ)) => ∑ j, z.1 j*atom j z.2) :=
    continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_fst).mul
      ((continuous_model_form (atom j)).comp continuous_snd)
  apply h.congr
  rintro ⟨v,a⟩
  simp only [eq v,QuadraticMap.sum_apply,QuadraticMap.smul_apply,smul_eq_mul]

private theorem sign_positive_multiple {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) {a : ℝ} (ha : 0 < a) :
    sigPos (a • Q) = sigPos Q ∧ sigNeg (a • Q) = sigNeg Q := by
  have hp (P : QuadraticForm ℝ V) : sigPos (a • P) = sigPos P := by
    apply le_antisymm
    · obtain ⟨L,hr,hpos⟩ := exists_finrank_eq_sigPos_and_posDef (a • P)
      rw [← hr]
      apply le_sigPos_of_posDef
      intro v hv
      have hh : 0 < a * P (v : V) := hpos v hv
      change 0 < P (v : V)
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le h)) hh
    · obtain ⟨L,hr,hpos⟩ := exists_finrank_eq_sigPos_and_posDef P
      rw [← hr]
      apply le_sigPos_of_posDef
      intro v hv
      exact mul_pos ha (hpos v hv)
  refine ⟨hp Q,?_⟩
  rw [← sigPos_neg,← sigPos_neg]
  have eq : -(a • Q) = a • (-Q) := by
    ext v
    change -(a * Q v)=a * -(Q v)
    ring
  rw [eq]
  exact hp (-Q)

end UnitForms

section Release

open Metric Filter

variable {n q : ℕ} {I₀ E H M P : Type*} [Fintype I₀]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [CompactSpace M] [PseudoMetricSpace P]

private theorem plateau_coordinates (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (c : A.centers) (x : M) (hc : A.bump c x = 1)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    ∃ hx : x ∈ (extChartAt I (c : M)).source,
      cotangentFrameCoordinates (chart_tangent_equiv hx).choose b (mvfderiv I f x) =
        fun j => atlasScalarFirst A b f x (c,j) := by
  have hx := (A.bump c).tsupport_subset_extChartAt_source
    (subset_tsupport _ (show A.bump c x ≠ 0 by rw [hc]; norm_num))
  refine ⟨hx,?_⟩
  funext j
  rw [atlasScalarFirst_intrinsic A b f hf]
  simp only [atlasDirectionVector,dif_pos hx,hc,one_smul]
  rfl

/-- A genuine release neighborhood in a family of actual smooth ordinary
fields. The compact sets are the unit forms of low inertia and the plateau
sets of the finite atlas. No fixed rank of the kernel is needed. -/
theorem release_ordinary_family (hn : 0 < n) (name : Fin q ≃ FullPositions n hn I₀)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : P → I₀ → M → ℝ) (hf : ∀ i, AtlasFirstFamily A b (fun p => F p i))
    (k m : ℕ) (p₀ : P) (hbase : ordinaryInertia (I := I) hn name (F p₀) k m) :
    ∃ O : Set P, IsOpen O ∧ p₀ ∈ O ∧ ∀ p ∈ O, ordinaryInertia (I := I) hn name (F p) k m := by
  classical
  let X := Fin n → ℝ
  let Y := Fin (Module.finrank ℝ (QuadraticForm ℝ X)) → ℝ
  let eqv := formCoordinates n
  let bad : Set Y := sphere 0 1 ∩ {y | ¬(k ≤ sigPos (eqv.symm y) ∧ k ≤ sigNeg (eqv.symm y))}
  have hbad : IsCompact bad :=
    (isCompact_sphere _ _).inter_right (isClosed_lowInertia eqv.symm k (continuous_model_evaluation n))
  let core (c : A.centers) := {x : M | A.bump c x = 1}
  have hcore (c : A.centers) : IsCompact (core c) :=
    (isClosed_eq (A.bump c).continuous continuous_const).isCompact
  let D := {d : Finset (Fin q) // d.card ≤ m}
  let a (c : A.centers) (i : I₀) (p : P) (x : M) : X := fun j => atlasScalarFirst A b (F p i) x (c,j)
  let U (c : A.centers) (d : D) : Set (P × (M × Y)) := {w | ∃ i : I₀, ordinarySlot name i ∉ d.val ∧
    eqv.symm w.2.2 (a c i w.1 w.2.1) ≠ 0}
  have hU (c : A.centers) (d : D) : IsOpen (U c d) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨i,hi,hne⟩
    have ha : Continuous (fun w : P × (M × Y) => a c i w.1 w.2.1) :=
      continuous_pi fun j => ((hf i).2 (c,j)).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hopen : IsOpen {w : P × (M × Y) | eqv.symm w.2.2 (a c i w.1 w.2.1) ≠ 0} :=
      isOpen_ne_fun ((continuous_model_evaluation n).comp ((continuous_snd.comp continuous_snd).prodMk ha))
        continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds hne) fun z hz => ⟨i,hi,hz⟩
  have base (c : A.centers) (d : D) (z : M × Y) (hz : z ∈ core c ×ˢ bad) : (p₀,z) ∈ U c d := by
    obtain ⟨x,y⟩ := z
    obtain ⟨hx,hs,hbadY⟩ := hz
    obtain ⟨hc,_⟩ := plateau_coordinates A b c x hx (fun _ => 0) contMDiff_const
    let T := cotangentFrameCoordinates (chart_tangent_equiv hc).choose b
    let Q := (eqv.symm y).comp T.toLinearMap
    have hne : Q ≠ 0 := by
      intro h
      have hmodel : eqv.symm y = 0 := by
        ext v
        have he := congrArg (fun L : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ) => L (T.symm v)) h
        simpa only [Q,QuadraticMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
          QuadraticMap.zero_apply] using he
      have hy : y = 0 := eqv.symm.map_eq_zero_iff.mp hmodel
      have hh := mem_sphere_zero_iff_norm.mp hs
      simp [hy] at hh
    by_contra hmiss
    have hsign := hbase d.val d.property x Q hne (by
      intro i hi
      obtain ⟨_,he⟩ := plateau_coordinates A b c x hx (F p₀ i) ((hf i).1 p₀)
      change eqv.symm y (T (mvfderiv I (F p₀ i) x)) = 0
      rw [show T (mvfderiv I (F p₀ i) x) = a c i p₀ x from he]
      by_contra h
      exact hmiss ⟨i,hi,h⟩)
    have e : QuadraticMap.Equivalent (eqv.symm y) Q := ⟨(eqv.symm y).isometryEquivOfCompLinearEquiv T⟩
    apply hbadY
    rw [e.sigPos_eq,e.sigNeg_eq]
    exact hsign
  choose δ hδ hball using fun c => compactChartParameterNeighborhood (core c ×ˢ bad)
    ((hcore c).prod hbad) (U c) (hU c) p₀ (base c)
  let O := ⋂ c : A.centers, ball p₀ (δ c)
  refine ⟨O,isOpen_iInter_of_finite (fun _ => isOpen_ball),mem_iInter.mpr (fun c => mem_ball_self (hδ c)),?_⟩
  intro p hp del hdel x Q hQ hkill
  obtain ⟨c,hc,hplate⟩ := A.covers x
  have hx := hplate.eq_of_nhds
  let T := cotangentFrameCoordinates (chart_tangent_equiv hc).choose b
  let Qm := Q.comp T.symm.toLinearMap
  have e : QuadraticMap.Equivalent Q Qm := ⟨Q.isometryEquivOfCompLinearEquiv T.symm⟩
  let v := eqv Qm
  have hv : v ≠ 0 := by
    intro h
    have hmodel : Qm = 0 := eqv.map_eq_zero_iff.mp h
    apply hQ
    ext z
    have he := congrArg (fun B : QuadraticForm ℝ X => B (T z)) hmodel
    simpa only [Qm,QuadraticMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      QuadraticMap.zero_apply] using he
  let y := ‖v‖⁻¹ • v
  have hnrm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hy : y ∈ sphere (0 : Y) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnrm),inv_mul_cancel₀ hnrm.ne']
  have hyQ : eqv.symm y = ‖v‖⁻¹ • Qm := by simp [y,v]
  have hscale := sign_positive_multiple Qm (inv_pos.mpr hnrm)
  rw [e.sigPos_eq,e.sigNeg_eq,← hscale.1,← hscale.2,← hyQ]
  by_contra hfail
  let d : D := ⟨del,hdel⟩
  have hwindow : (p,(x,y)) ∈ U c d := hball c d ⟨ball_subset_closedBall (mem_iInter.mp hp c),
    hx,hy,hfail⟩
  obtain ⟨i,hi,he⟩ := hwindow
  obtain ⟨_,heval⟩ := plateau_coordinates A b c x hx (F p i) ((hf i).1 p)
  have hr : T (mvfderiv I (F p i) x) = a c i p x := heval
  apply he
  rw [hyQ,← hr]
  change ‖v‖⁻¹ * Q (T.symm (T (mvfderiv I (F p i) x))) = 0
  rw [T.symm_apply_apply,hkill i hi,mul_zero]

end Release

section Affine

open Metric Filter MeasureTheory

variable {n q C p : ℕ} {I₀ E H M N : Type*} [Fintype I₀] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- Nonzero scalar multiples in independent rows preserve the physical
annihilator and both inertias for every deletion. -/
theorem ordinaryInertia_rescale (hn : 0 < n) (name : Fin q ≃ FullPositions n hn I₀)
    (F G : I₀ → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i))
    (s : I₀ → ℝ) (hs : ∀ i, s i ≠ 0) (hrow : ∀ i, G i = s i • F i) (k m : ℕ) :
    ordinaryInertia (I := I) hn name F k m ↔ ordinaryInertia (I := I) hn name G k m := by
  have hzero (i : I₀) (x : M) (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ)) :
      Q (mvfderiv I (G i) x) = 0 ↔ Q (mvfderiv I (F i) x) = 0 := by
    have hdiff : mvfderiv I (s i • F i) x = s i • mvfderiv I (F i) x := by
      change mvfderiv I ((fun _ : M => s i) * F i) x = _
      rw [mvfderiv_mul mdifferentiableAt_const ((hf i).mdifferentiableAt (by simp)),mvfderiv_const]
      simp
    rw [hrow,hdiff,QuadraticMap.map_smul]
    simp [smul_eq_mul,hs]
  constructor
  · intro h d hd x Q hQ hg
    exact h d hd x Q hQ fun i hi => (hzero i x Q).mp (hg i hi)
  · intro h d hd x Q hQ hg
    exact h d hd x Q hQ fun i hi => (hzero i x Q).mpr (hg i hi)

private theorem homogeneousAtlasFamily (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (i : N) : AtlasFirstFamily A b
      (fun w : ℝ × FiniteJetParameters A N => finiteJetField A w.2 i) := by
  letI : FiniteDimensional ℝ (FiniteJetParameters A N) := finiteJetParameters_finite A
  let B := Module.finBasis ℝ (FiniteJetParameters A N)
  let atom (j) := finiteJetField A (B j) i
  let coef (w : ℝ × FiniteJetParameters A N) (j) : ℝ := B.repr w.2 j
  have hc (j) : Continuous (fun w => coef w j) :=
    (B.coord j).toContinuousLinearMap.continuous.comp continuous_snd
  have heq (w : ℝ × FiniteJetParameters A N) : finiteJetField A w.2 i = linearMaterialPotential (coef w) atom := by
    funext x
    calc
      finiteJetField A w.2 i x = finiteJetValueCLM A i x (∑ j, B.repr w.2 j • B j) := by rw [B.sum_repr]; rfl
      _ = _ := by simp only [map_sum,map_smul,linearMaterialPotential,coef,atom,finiteJetValueCLM_apply,smul_eq_mul]
  refine ⟨fun _ => finiteJetField_contMDiff A _ _,?_⟩
  intro j
  simp_rw [heq]
  exact continuous_atlasFirst_from_fixed_fields A b atom (fun _ => finiteJetField_contMDiff A _ _) coef hc j

/-- For the prescribed base fields, an open set of parameters of their
original affine spray has the inertia bound. The positive rescaling is
applied to the homogeneous perturbation within that same parameter space.
Thus arbitrary pre-existing ordinary functions need no pair identities. -/
theorem funded_affine_inertia_open [CompactSpace M] (hn : 0 < n) (htail : fundedInertiaThreshold C ≤ n)
    (hq : q = (n-1).choose 2) (name : Fin q ≃ FullPositions n hn I₀) (ord : I₀ ↪ N)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) :
    ∃ O : Set (FiniteJetParameters A N), IsOpen O ∧ O.Nonempty ∧ ∀ t ∈ O,
      ordinaryInertia (I := I) hn name (fun i => affineGlobalField A f₀ t (ord i)) (n/8) (C*(Nat.sqrt n+1)) := by
  obtain ⟨v,hv⟩ := elect_funded_homogeneous hn htail hq name ord A b hdim
  let P := FiniteJetParameters A N
  let F (w : ℝ × P) (i : I₀) (x : M) := finiteJetField A w.2 (ord i) x+w.1*f₀ (ord i) x
  have smooth (i : I₀) : AtlasFirstFamily A b (fun w => F w i) :=
    AtlasFirstFamily.addScaled A b _ _ (homogeneousAtlasFamily A b (ord i))
      (AtlasFirstFamily.fixed A b (f₀ (ord i)) (hf _)) Prod.fst continuous_fst
  have atZero : F (0,v) = fun i => finiteJetField A v (ord i) := by
    funext i x
    simp [F]
  obtain ⟨U,hU,hvU,release⟩ := release_ordinary_family hn name A b F smooth
    (n/8) (C*(Nat.sqrt n+1)) (0,v) (by simpa only [atZero] using hv)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU (0,v) hvU
  let η := δ/2
  have hη : 0 < η := half_pos hδ
  have hp : (η,v) ∈ U := by
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos hη,max_eq_left hη.le]
    exact half_lt_self hδ
  let slice (w : P) : ℝ × P := (η,η • w)
  have scale : Continuous (fun w : P => η • w) :=
    (η • (ContinuousLinearMap.id ℝ P)).continuous
  have hs : Continuous slice := (continuous_const (y := η)).prodMk scale
  have base : slice (η⁻¹ • v) = (η,v) := by simp [slice,smul_smul,hη.ne']
  refine ⟨slice ⁻¹' U,hU.preimage hs,⟨η⁻¹ • v,by change slice (η⁻¹ • v) ∈ U; rwa [base]⟩,?_⟩
  intro w hw
  have heq (i : I₀) : F (slice w) i = η • affineGlobalField A f₀ w (ord i) := by
    funext x
    change finiteJetField A (η • w) (ord i) x+η*f₀ (ord i) x = η*(f₀ (ord i) x+finiteJetField A w (ord i) x)
    have h := (finiteJetValueCLM A (ord i) x).map_smul η w
    change finiteJetField A (η • w) (ord i) x = η*finiteJetField A w (ord i) x at h
    rw [h]
    ring
  exact (ordinaryInertia_rescale hn name (fun i => affineGlobalField A f₀ w (ord i))
    (F (slice w)) (fun i => (hf _).add (finiteJetField_contMDiff A w _)) (fun _ => η)
    (fun _ => hη.ne') heq _ _).mpr (release _ hw)

/-- Intersect the actual released inertia region with any previously
proved conull geometric election on the same full indexed affine spray. -/
theorem elect_funded_inertia_with_ae [CompactSpace M] (hn : 0 < n) (htail : fundedInertiaThreshold C ≤ n)
    (hq : q = (n-1).choose 2) (name : Fin q ≃ FullPositions n hn I₀) (ord : I₀ ↪ N)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (good : (Fin p → ℝ) → Prop) (hgood : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), good t) :
    ∃ t, good t ∧ ordinaryInertia (I := I) hn name (fun i => affineGlobalField A f₀ (coords t) (ord i))
      (n/8) (C*(Nat.sqrt n+1)) := by
  obtain ⟨O,hO,⟨w,hw⟩,hin⟩ := funded_affine_inertia_open hn htail hq name ord A b hdim f₀ hf
  have hpos : volume (coords ⁻¹' O) ≠ 0 :=
    ((hO.preimage coords.continuous).measure_pos volume ⟨coords.symm w,by simpa using hw⟩).ne'
  obtain ⟨t,ht,hg⟩ := ((frequently_ae_mem_iff.mpr hpos).and_eventually hgood).exists
  exact ⟨t,hg,hin _ ht⟩

end Affine

#print axioms funded_batch_bill
#print axioms elect_funded_homogeneous
#print axioms release_ordinary_family
#print axioms funded_affine_inertia_open
#print axioms elect_funded_inertia_with_ae


section Restored

open FlagStarRows DenseRewrittenFunding DenseFundedCharacters Incidence.MasterGroup Incidence.FundedBaseline
  Incidence.OldClassification Incidence.OldRows Incidence.BaselineBlocks Incidence.PhysicalRegister MeasureTheory

variable {n q p : ℕ} {I₀ E H M U V Mark : Type*}
  [Fintype I₀] [Fintype U] [Fintype V] [Fintype Mark]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [CompactSpace M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

omit [CompactSpace M] in
/-- The restored funded table retains each of its original ordinary
functions at the very same ordinary slot, for all choices of cutoffs. -/
theorem restored_ordinary (pos : 0 < n) (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n)
    (name : Fin q ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (i : I₀) :
    restoredScalarList pos axis z m name ρ θ raw (ordinarySlot name i) = raw (.inl (ordinaryRawInput i)) := by
  have hs : name (ordinarySlot name i) = ordinaryName i := name.apply_symm_apply _
  simp only [restoredScalarList,hs,ordinaryName,scalar,rewrittenFundedScalar,fundedOldPotential]
  exact physical_free_scalar (z.integerRead axis) (fun j => raw (.inl j)) (.inr (.inl i))

/-- The numerical and cutoff elections can be performed after entering
this single open raw region. Every integer candidate then has the stated
inertia on the kernel of the true surviving held rows for up to (35S)
deletions. The implication also accepts nonzero rescalings of their firsts. -/
theorem funded_integer_inertia_region (pos : 0 < n) (htail : fundedInertiaThreshold 35 ≤ n)
    (hq : q = (n-1).choose 2) (name : Fin q ≃ FullPositions n pos I₀)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) :
    ∃ O : Set (Fin p → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ t ∈ O,
      ∀ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n)
        (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ),
      let F := restoredScalarList pos axis z m name ρ θ (affineGlobalField A f₀ (coords t))
      ∀ (x : M) (d : Finset (Fin q)), d.card ≤ 35*(Nat.sqrt n+1) →
        ∀ Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ), Q ≠ 0 →
        ∀ s : Fin q → ℝ, (∀ i, i ∉ d → s i ≠ 0) →
          (∀ i, i ∉ d → Q (s i • mvfderiv I (F i) x) = 0) →
          n/8 ≤ sigPos Q ∧ n/8 ≤ sigNeg Q := by
  let ord : I₀ ↪ Original n I₀ V U ⊕ Supplies pos := ordinaryRawInput.trans Function.Embedding.inl
  obtain ⟨W,hW,⟨w,hw⟩,good⟩ := funded_affine_inertia_open pos htail hq name ord A b hdim f₀ hf
  refine ⟨coords ⁻¹' W,hW.preimage coords.continuous,⟨coords.symm w,by simpa using hw⟩,?_⟩
  intro t ht z m ρ θ F x d hd Q hQ s hs hkill
  apply good (coords t) ht d hd x Q hQ
  intro i hi
  have hh := hkill (ordinarySlot name i) hi
  have hscale := hs (ordinarySlot name i) hi
  change Q (s (ordinarySlot name i) • mvfderiv I
    (restoredScalarList pos axis z m name ρ θ (affineGlobalField A f₀ (coords t)) (ordinarySlot name i)) x) = 0 at hh
  rw [restored_ordinary,QuadraticMap.map_smul] at hh
  change Q (mvfderiv I (affineGlobalField A f₀ (coords t) (.inl (ordinaryRawInput i))) x)=0
  simpa only [smul_eq_mul,mul_eq_zero,hscale,false_or] using hh

end Restored

#print axioms restored_ordinary
#print axioms funded_integer_inertia_region

end CriticalEmbedding.Coefficients.FundedInertia
