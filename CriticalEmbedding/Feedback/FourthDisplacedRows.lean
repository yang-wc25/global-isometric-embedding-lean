import CriticalEmbedding.Feedback.FourthQuadraticReceiver

/-!
# Reuse of the primary quadratic rows under centered displacement

Only the smooth slot moves.  Every old folded row away from zero and
the original signed letters therefore gives the same principal on
every observer.  The hypothesis on the inherited labels is precisely
the exclusion for an active quadratic list of a mean-zero primary
('selected_quadratic_label_no_single_character' and the primary cover).
It is not assumed that different labels have different readings.

The unchanged inverse geometry is insufficient on its own.  The last
theorem adds one actual normal field and charges the full difference of
the two observed sources, including any newly created singletons.
-/

noncomputable section
open Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
namespace FourthPolarization

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)

variable {idx : Type v} [Fintype idx] {κ : Type*} [DecidableEq κ]
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M


local notation "Row" => κ →₀ ℤ

private def sourcePair (a b : Row) (l r : Y × Y) : (Row →₀ ℝ) × (Row →₀ ℝ) :=
  (Finsupp.single (a-b) ((inner ℝ l.1 r.1 + inner ℝ l.2 r.2)/2) +
     Finsupp.single (a+b) ((inner ℝ l.1 r.1 - inner ℝ l.2 r.2)/2),
   Finsupp.single (a-b) ((inner ℝ l.2 r.1 - inner ℝ l.1 r.2)/2) +
     Finsupp.single (a+b) ((inner ℝ l.2 r.1 + inner ℝ l.1 r.2)/2))

private def foldAt (k : Row) : ((Row →₀ ℝ) × (Row →₀ ℝ)) →+ ℂ where
  toFun f := foldedIntegerSource f k
  map_zero' := by simp [foldedIntegerSource]
  map_add' := by intros; simp [foldedIntegerSource] <;> ring

set_option maxHeartbeats 1200000 in
private theorem gram_pairs {A : QuarticWeight n M} {pa : WeightCarrierTable A}
    (ka : LiftedWeightCarriers pa Row) (e : OpenPartialHomeomorph M X) (z u v : X) :
    physicalGramCoefficients ka ka e z u v =
      ∑ i, ∑ l, sourcePair (ka.slotLabel i) (ka.slotLabel l)
        (realVelocityCoefficients pa e z u i) (realVelocityCoefficients pa e z v l) := by
  simp [physicalGramCoefficients, trigGramCoefficients, Fintype.sum_sum_type,
    jointVelocityLabels, jointLeftVelocity, jointRightVelocity, sourcePair]
  have pairZero : ((0,0) : (Row →₀ ℝ) × (Row →₀ ℝ)) = 0 := rfl
  simp only [pairZero,zero_add,add_zero]

set_option maxHeartbeats 1200000 in
private theorem gram_split {A : QuarticWeight n M} {pa : WeightCarrierTable A}
    (ka : LiftedWeightCarriers pa Row) (e : OpenPartialHomeomorph M X) (z u v : X) (k : Row)
    (off : ∀ a, k ≠ ka.label a ∧ k ≠ -ka.label a) :
    foldAt k (physicalGramCoefficients ka ka e z u v) =
      (if k = 0 then ((2 * inner ℝ (weightChartVelocity e A.mean z u)
        (weightChartVelocity e A.mean z v) : ℝ) : ℂ) else 0) +
      ∑ i, ∑ l, foldAt k (sourcePair (ka.label i) (ka.label l)
        (realVelocityCoefficients pa e z u (some i))
        (realVelocityCoefficients pa e z v (some l))) := by
  have miss (a : Fin A.count) :
      ka.label a ≠ k ∧ ka.label a ≠ -k ∧ -ka.label a ≠ k ∧ -ka.label a ≠ -k := by
    obtain ⟨pos,neg⟩ := off a
    exact ⟨Ne.symm pos, fun h ↦ neg (by rw [h, neg_neg]), Ne.symm neg,
      fun h ↦ pos (by simpa using congrArg Neg.neg h.symm)⟩
  have first (a : Fin A.count) (l r : Y × Y) :
      foldAt k (sourcePair 0 (ka.label a) l r) = 0 := by
    obtain ⟨p,r₁,q,r₂⟩ := miss a
    simp [foldAt, sourcePair, foldedIntegerSource, Finsupp.single_apply,p,q,r₁,r₂]
  have second (a : Fin A.count) (l r : Y × Y) :
      foldAt k (sourcePair (ka.label a) 0 l r) = 0 := by
    obtain ⟨p,r₁,q,r₂⟩ := miss a
    simp [foldAt, sourcePair, foldedIntegerSource, Finsupp.single_apply,p,q,r₁,r₂]
  have zero (w : X) : (realVelocityCoefficients pa e z w none).1 =
      weightChartVelocity e A.mean z w := by
    simpa [LiftedWeightCarriers.slotLabel,weightRealSlot] using ka.realizes_slot e z w none
  have center (l r : Y × Y) :
      foldAt k (sourcePair 0 0 l r) =
        if k = 0 then ((2 * inner ℝ l.1 r.1 : ℝ) : ℂ) else 0 := by
    by_cases hk : k = 0
    · subst k
      simp [foldAt,sourcePair,foldedIntegerSource] <;> ring
    · simp [foldAt,sourcePair,foldedIntegerSource,Finsupp.single_apply,hk,Ne.symm hk]
  rw [gram_pairs]
  simp only [map_add,map_sum,Fintype.sum_option,LiftedWeightCarriers.slotLabel,first,second,
    center,zero,Finset.sum_const_zero,zero_add,add_zero]

theorem displaced_forcing {L : Site} (U : Weight) (B C : QuarticWeight n M) (x y : ℝ)
    (b : idx) (z u v : X) (k : Row) (off : ∀ a, k ≠ U.label a ∧ k ≠ -U.label a) :
    let V := displaced U B C x y
    let G := fun W : M → Y ↦ inner ℝ (weightChartVelocity (L.chart b) W z u)
       (weightChartVelocity (L.chart b) W z v)
    foldedIntegerSource (L.forcing V V V 0 b u v z) k =
      foldedIntegerSource (L.forcing U U U 0 b u v z) k +
        if k = 0 then ((2*(G U.weight.mean - G V.weight.mean) : ℝ) : ℂ) else 0 := by
  intro V G
  let f := fun W : Weight ↦ W.carriers (L.phase b) (L.wavelength b)
  change foldAt k (-physicalGramCoefficients (f V) (f V) (L.chart b) z u v) =
    foldAt k (-physicalGramCoefficients (f U) (f U) (L.chart b) z u v) + _
  have step (W : Weight) (ho : ∀ a, k ≠ W.label a ∧ k ≠ -W.label a) :=
    gram_split (f W) (L.chart b) z u v k ho
  rw [map_neg,map_neg,step V off,step U off]
  have re {a b : ℝ} (c d : ℂ) (eq : c = d) :
      -((if k = 0 then ((2*b : ℝ) : ℂ) else 0) + c) =
      -((if k = 0 then ((2*a : ℝ) : ℂ) else 0) + d) +
        if k = 0 then ((2*(a-b) : ℝ) : ℂ) else 0 := by
    rw [eq]
    by_cases h : k = 0 <;> simp [h] <;> ring
  apply re (a:=G U.weight.mean) (b:=G V.weight.mean)
  rfl

/-- The true zero mode of each displaced second-stage source is
changed only by the Gram of the actual mean. No pairwise distinctness
of the integer wave labels is necessary. -/
theorem displaced_zero {L : Site} (U : Weight) (cover : MixedPrimaryCover L U)
    (B C : QuarticWeight n M) (x y : ℝ) (b : idx) (z u v : X) :
    let V := displaced U B C x y
    let G := fun W : M → Y ↦ inner ℝ (weightChartVelocity (L.chart b) W z u)
      (weightChartVelocity (L.chart b) W z v)
    (L.forcing V V V 0 b u v z).1 0 =
      (L.forcing U U U 0 b u v z).1 0 + G U.weight.mean - G V.weight.mean := by
  intro V G
  have miss (a : Fin U.weight.count) : (0 : Row) ≠ U.label a ∧ (0 : Row) ≠ -U.label a := by
    have nonzero : U.label a ≠ 0 := by
      rcases cover.label a with h | h <;> rw [h] <;> simp
    exact ⟨Ne.symm nonzero,Ne.symm (neg_ne_zero.mpr nonzero)⟩
  have val := congrArg Complex.re (displaced_forcing (L:=L) U B C x y b z u v 0 miss)
  have zero (f : (Row →₀ ℝ) × (Row →₀ ℝ)) : (foldedIntegerSource f 0).re = 2 * f.1 0 := by
    simp [foldedIntegerSource, two_mul]
  change (foldedIntegerSource (L.forcing V V V 0 b u v z) 0).re =
    (foldedIntegerSource (L.forcing U U U 0 b u v z) 0 +
      if (0 : Row) = 0 then ((2*(G U.weight.mean - G V.weight.mean) : ℝ) : ℂ) else 0).re at val
  rw [if_pos rfl, Complex.add_re, Complex.ofReal_re, zero, zero] at val
  linarith only [val]



/-- Pack the smooth original mean alone. This does not change the
observer or the amplitude and does not create any fictitious mode. -/
def smoothPart (A : QuarticWeight n M) : QuarticWeight n M :=
  QuarticWeight.fromComponents (fun _ : Fin 0 ↦ 0) ⟨A.mean,A.meanSmooth⟩ (fun a ↦ Fin.elim0 a)

private theorem smoothPart_field (A : QuarticWeight n M) : (smoothPart A).field = A.mean := by
  have emp : (Finset.univ : Finset (Fin (smoothPart A).count)) = ∅ := by
    change (Finset.univ : Finset (Fin 0)) = ∅
    exact Finset.univ_eq_empty
  change A.mean + ∑ a : Fin (smoothPart A).count, (smoothPart A).realField a = A.mean
  rw [emp,Finset.sum_empty,add_zero]

/-- Project before taking absolute values. Even if B,C have arbitrarily
many resonant slots, no C-square or B–C product remains in the signed
mean. The B-square here is the actual (not demodulated) Gram. -/
theorem displaced_signed_mean {L : Site} (U : Weight) (cover : MixedPrimaryCover L U)
    (B C : QuarticWeight n M) {t : ℝ} (pt : 0 < t) (b : idx) (z u v : X) :
    let zeroRead := fun x y ↦
      let V := displaced U B C x y
      (L.forcing V V V 0 b u v z).1 0
    project t (zeroRead (2*t) (2*Real.sqrt t)) (zeroRead (2*t) (-2*Real.sqrt t))
      (zeroRead (-2*t) 0) =
      quarticPacketComponent (L.chart b) u v (quarticFourthForcing (smoothPart U.weight) B C) z := by
  intro zeroRead
  let e := L.chart b
  let G := fun W : M → Y ↦ inner ℝ (weightChartVelocity e W z u) (weightChartVelocity e W z v)
  let d := quarticPacketComponent e u v L.demand.val z
  let row := (L.forcing U U U 0 b u v z).1 0 + G U.weight.mean
  have part (x y : ℝ) : zeroRead x y = row - G (U.weight.mean + x • C.field + y • B.field) :=
    displaced_zero U cover B C x y b z u v
  have proj := projection pt L.demand (smoothPart U.weight) B C
    (e.symm z) (inverseChartTangent e z u) (inverseChartTangent e z v)
  change _ = project t (d - G (plus t (smoothPart U.weight) B C))
    (d - G (reflected t (smoothPart U.weight) B C)) (d - G (axis t (smoothPart U.weight) C)) at proj
  have goal : quarticPacketComponent (L.chart b) u v (quarticFourthForcing (smoothPart U.weight) B C) z =
      project t (d - G (plus t (smoothPart U.weight) B C))
        (d - G (reflected t (smoothPart U.weight) B C)) (d - G (axis t (smoothPart U.weight) C)) := proj
  rw [part,part,part,goal]
  simp only [plus,reflected,axis,smoothPart_field,zero_smul,add_zero,project,smul_eq_mul]
  ring

private theorem add_jet {f g : X → ℝ} {z : X} {k : ℕ} {δ P Q : ℝ} (hp : 0 ≤ δ)
    (a : QuarticComponentJet f z k δ P) (b : QuarticComponentJet g z k δ Q) :
    Nonempty (QuarticComponentJet (f+g) z k δ (P+Q)) := by
  let O := a.window ∩ b.window
  have op : IsOpen O := a.isOpen.inter b.isOpen
  have hit : z ∈ O := ⟨a.mem,b.mem⟩
  have hf := a.reg.mono (show O ⊆ a.window from Set.inter_subset_left)
  have hg := b.reg.mono (show O ⊆ b.window from Set.inter_subset_right)
  refine ⟨⟨O,op,hit,hf.add hg,?_⟩⟩
  rw [iteratedFDerivWithin_add_apply hf hg op.uniqueDiffOn hit]
  calc
    _ ≤ δ^k * (_ + _) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hp _)
    _ ≤ P+Q := by rw [mul_add]; exact add_le_add (a.restrict_bound op hit) (b.restrict_bound op hit)

private theorem restrict_reading {G : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {P : QuarticMeanField n M} {O T : Set X} {f : X → X → X → ℝ}
    (h : T ⊆ O) (r : NormalMeanReading G e σ P O f) : NormalMeanReading G e σ P T f := by
  cases r with
  | active C sub eq ann =>
    exact NormalMeanReading.active C (h.trans sub) (eq.mono h) (fun y hy ↦ ann y (h hy))
  | inactive off => exact NormalMeanReading.inactive (fun y hy ↦ off y (h hy))

/-- A single additional normal response is enough for a change in the
observed forcing. Its defect is charged after subtraction from the
change, never by taking absolute values of the two forces separately. -/
theorem inherit_book {N n₀ : ℕ} {P : Fin n₀ → QuarticMeanField n M}
    {W W' : QuarticComponentData n idx N} {chart : idx → OpenPartialHomeomorph M X}
    {obs : idx → Set X} {F₀ : M → Y} {σ δ : ℝ} (hp : 0 ≤ δ) {m : ℕ}
    {Q Q' : SelectedMeanForcing n M idx}
    (old : FourierMeanErrorBounds Q W chart obs F₀ σ δ m Finset.univ P)
    (same : W'.carrier = W.carrier) (same' : W'.principal = W.principal)
    (patch : QuarticMeanField n M) (E₀ : idx → X → ℕ → ℝ)
    (paid : ∀ b z, z ∈ obs b → ∀ k ≤ m, W.meanError b z k + E₀ b z k ≤ W'.meanError b z k)
    (delta : ∀ b z, z ∈ obs b → ∀ k ≤ m, ∀ u v : X,
      ∃ (O : Set X) (f : X → X → X → ℝ), IsOpen O ∧ z ∈ O ∧
        NormalMeanReading F₀ (chart b) σ patch O f ∧
        Nonempty (QuarticComponentJet (fun y ↦ Q'.observed b (chart b) y u v -
          Q.observed b (chart b) y u v - f u v y) z k δ (E₀ b z k * (‖u‖ * ‖v‖)))) :
    FourierMeanErrorBounds Q' W' chart obs F₀ σ δ m Finset.univ
      (Fin.cons patch P : Fin (n₀+1) → QuarticMeanField n M) := by
  intro b z hz k hk u v
  obtain ⟨O,r,q,c,d,ho,zo,reads,fee,⟨sample⟩,continuum⟩ := old b z hz k hk u v
  obtain ⟨T,f,ht,zt,normRead,⟨fresh⟩⟩ := delta b z hz k hk u v
  let read := (Fin.cons f r : Fin (n₀+1) → X → X → X → ℝ)
  refine ⟨O ∩ T,read,q+f u v,c+E₀ b z k*(‖u‖*‖v‖),d,ho.inter ht,⟨zo,zt⟩,?_,?_,?_,?_⟩
  · intro i hi
    cases i using Fin.cases with
    | zero => simpa [read] using restrict_reading (T:=O ∩ T) Set.inter_subset_right normRead
    | succ l => simpa [read] using restrict_reading (T:=O ∩ T) Set.inter_subset_left (reads l (Finset.mem_univ _))
  · have total := mul_le_mul_of_nonneg_right (paid b z hz k hk)
      (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    rw [add_mul] at total
    linarith only [total,fee]
  · have plus := add_jet hp sample fresh
    rw [same,same']
    have eq :
        (fun y ↦ Q'.observed b (chart b) y u v -
          (∑ l, (W.carrier b l y * W.principal b l u v y).re) - (q+f u v) y) =
        (fun y ↦ Q.observed b (chart b) y u v -
          (∑ l, (W.carrier b l y * W.principal b l u v y).re) - q y) +
        (fun y ↦ Q'.observed b (chart b) y u v - Q.observed b (chart b) y u v - f u v y) := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [eq]
    exact plus
  · have eq :
        (fun y ↦ (q+f u v) y - ∑ l, read l u v y) = fun y ↦ q y - ∑ l, r l u v y := by
      funext y
      simp only [read,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.add_apply]
      ring
    rw [eq]
    exact continuum

section Stages
variable {q : ℕ} {J S F Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space M]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)


/-- Both Jacobian orderings of every inherited principal remain
correct, in every observer, on the full charged domain. -/
theorem displaced_reads
    {L : MixedPhysicalSite κ idx n M} {U : MixedPhysicalWeight κ n M} {cover : MixedPrimaryCover L U}
    {R : MixedInverseRates} {rate : MixedStageRates} {m d : ℕ}
    (s₀ : MixedStageInput (Cut:=Cut) (q:=q) j dual basis L R rate m d U U U 0 cover)
    (outside : ∀ a, (s₀.words a).label ≠ 0 ∧
      ∀ l, (s₀.words a).label ≠ U.label l ∧ (s₀.words a).label ≠ -U.label l)
    (B C : QuarticWeight n M) (x y : ℝ) (b : idx) (a : Fin s₀.count) :
    let V := displaced U B C x y
    (s₀.words a).reads j (L.chart (s₀.words a).source) (L.chart b) (s₀.mask a)
      (L.forcing V V V 0 b) := by
  intro V z hz hobs u v
  have same (s t p : X) :
      foldedIntegerSource (L.forcing V V V 0 b s t p) (s₀.words a).label =
      foldedIntegerSource (L.forcing U U U 0 b s t p) (s₀.words a).label := by
    simpa only [if_neg (outside a).1,add_zero] using
      displaced_forcing (L:=L) U B C x y b p s t _ (outside a).2
  dsimp only
  rw [same,same]
  exact s₀.reads b a z hz hobs u v

set_option maxHeartbeats 1200000 in
/-- No new inverse geometry, seed, band, count, word, cutoff,
or depth assumption at any of the three displacements. The price
of leaving the inherited active list unchanged is that the genuine
new singletons must now be dealt with by the unabsorbed remainder
in 'delta'. It is not enough to pay just the zero character. -/
theorem displaced_stage
    {L : MixedPhysicalSite κ idx n M} {U : MixedPhysicalWeight κ n M} {cover : MixedPrimaryCover L U}
    {R : MixedInverseRates} {rate : MixedStageRates} {m d : ℕ}
    (s₀ : MixedStageInput (Cut:=Cut) (q:=q) j dual basis L R rate m d U U U 0 cover)
    (outside : ∀ a, (s₀.words a).label ≠ 0 ∧
      ∀ l, (s₀.words a).label ≠ U.label l ∧ (s₀.words a).label ≠ -U.label l)
    (B C : QuarticWeight n M) (x y : ℝ)
    (N₀ : QuarticMeanField n M)
    (value : idx → X → ℝ) (err : idx → X → ℕ → ℝ)
    (pos : ∀ b z, z ∈ L.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ (Fin.cons N₀ s₀.summands : Fin (s₀.meanCount+1) → QuarticMeanField n M)).field ∘
        ((L.chart b).symm : X → M)) z m L.δ ≤ value b z)
    (delta : let V := displaced U B C x y
      let Q := mixedChartSelection L.demand U U U L.phase L.wavelength 0
      let Q' := mixedChartSelection L.demand V V V L.phase L.wavelength 0
      ∀ b z, z ∈ L.obs b → ∀ k ≤ m, ∀ u v : X,
        ∃ (O : Set X) (f : X → X → X → ℝ), IsOpen O ∧ z ∈ O ∧
          NormalMeanReading L.G (L.chart b) L.slope N₀ O f ∧
          Nonempty (QuarticComponentJet (fun y ↦ Q'.observed b (L.chart b) y u v -
            Q.observed b (L.chart b) y u v - f u v y) z k L.δ
            ((err b z k - s₀.meanError b z k) * (‖u‖ * ‖v‖))))
    (move : ∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude)^(1+1:ℕ)*value b z ≤
      rate.meanMovement*(L.amplitude^((((1:ℕ):ℝ)+1)/2-1/40)*L.δ^(-3*((1:ℕ):ℝ)/2)))
    (last : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, (Real.sqrt L.amplitude)^(1+1:ℕ)*err b z k ≤
      rate.meanError*L.amplitude^(2+1/8:ℝ)) :
    let V := displaced U B C x y
    Nonempty (MixedStageInput (Cut:=Cut) (q:=q) j dual basis L R rate m d V V V 0
      (displacedCover cover B C x y)) := by
  intro V
  refine ⟨⟨s₀.count,s₀.words,s₀.cut,s₀.unique,s₀.mask,?_,s₀.geometry,s₀.inWindow,s₀.band,
    s₀.depthGain,s₀.smallGain,s₀.reserve,s₀.seedBound,s₀.cutCount,
    s₀.meanCount+1,Fin.cons N₀ s₀.summands,value,err,pos,?_,move,last⟩⟩
  · exact displaced_reads j dual basis s₀ outside B C x y
  · let fees := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m d
    let rows := mixedComponentData s₀.words j L.chart d m L.slope L.amplitude fees.1 fees.2
      (L.transition m) L.δ value err
    have hp : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
    refine inherit_book (W:=s₀.data j dual basis) (W':=rows) (Q':=mixedChartSelection L.demand V V V L.phase L.wavelength 0)
      hp s₀.meanBook rfl rfl N₀ (fun b z k ↦ err b z k - s₀.meanError b z k) ?_ delta
    intro b z _ k _
    change s₀.meanError b z k + (err b z k - s₀.meanError b z k) ≤ err b z k
    linarith

end Stages

#print axioms displaced_zero
#print axioms displaced_signed_mean
#print axioms displaced_reads
#print axioms displaced_stage

end FourthPolarization
end CriticalEmbedding.Convergence
end
