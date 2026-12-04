import CriticalEmbedding.Installation.MasterSeparationWindow
import CriticalEmbedding.Coefficients.Continuation.PreselectedSiteCutoffs
import CriticalEmbedding.Coefficients.Continuation.DetectorHostCover
import CriticalEmbedding.Incidence.ActualMasterRows
import CriticalEmbedding.Incidence.CodeDistance

/-! # The incidence site's actual target and the master code menu

The target of a site is a held row, and the receiver of that row is one
of two master families. Many sites may use one row and many rows may use
one family. The installed code on a row is the corresponding component
of the same rectangular code applied to the row's detector vector.
-/

noncomputable section
open Matrix Set Manifold
open scoped BigOperators Classical ContDiff
open CriticalEmbedding.Coefficients.Continuation
namespace CriticalEmbedding.Installation.SiteCodeMenu
open Incidence ElectedHarmonics MasterSeparationWindow
open SlowDebit

abbrev Mode (k : ℕ) := Sigma (fun _ : Fin 2 => Fin k)

variable {q k m n : ℕ} {O R S M : Type*} [Fintype S]
    (D : FourPartData O R (Fin q) (Mode k) S M)
    (target : S → Fin q) (χ : S → M → ℝ) (receiver : Fin q → Fin 2)

/-- Use all the physical held row labels and both actual families of public
groups. The coordinate of an unassigned family is exactly zero. -/
def bind (d : Fin q → Fin k → ℝ) : FourPartData O R (Fin q) (Mode k) S M :=
  { D with axes := Finset.univ
           modes := Finset.univ
           sites := fun i => Finset.univ.filter (fun s => target s = i)
           cutoff := χ
           code := fun i l => if receiver i = l.1 then d i l.2 else 0 }

abbrev fromCode (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ) :=
  bind D target χ receiver (fun i => C.mulVec (V i))

theorem siteSum_eq (d : Fin q → Fin k → ℝ) (i : Fin q) (x : M) :
    (bind D target χ receiver d).siteSum i x = siteAmplitude target χ i x := by
  simp only [FourPartData.siteSum,bind,siteAmplitude,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> rfl

theorem active_iff_code (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (i : Fin q) (p : Mode k × Fin 3) :
    p ∈ TerminalFourierData.activeMasterLabels (fromCode D target χ receiver C V) i ↔
      receiver i = p.1.1 ∧ C.mulVec (V i) p.1.2 ≠ 0 := by
  simp [TerminalFourierData.activeMasterLabels,bind,fromCode]

theorem actual_same_owner (d : Fin q → Fin k → ℝ) (i : Fin q)
    (p b : Mode k × Fin 3)
    (hp : p ∈ TerminalFourierData.activeMasterLabels (bind D target χ receiver d) i)
    (hb : b ∈ TerminalFourierData.activeMasterLabels (bind D target χ receiver d) i) :
    p.1.1 = b.1.1 := by
  simp [TerminalFourierData.activeMasterLabels,bind] at hp hb
  exact hp.1.symm.trans hb.1

/-- Identify the installed amplitudes with the actual row table, before
taking any square. The baseline coefficients are allowed to include the
pulse diagonal. -/
theorem masterRows_apply (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (baseline : Fin q → Matrix (Fin n) (Fin n) ℝ) (diag : Fin q → ℝ)
    (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ) (x : M) (i : Fin q) :
    let B := fromCode D target χ receiver C V
    Incidence.masterRows baseline receiver diag (fun t => siteAmplitude target χ t x)
      B.masterAmplitude C V H i =
      diag i • baseline i + (B.masterAmplitude * B.siteSum i x) •
        ∑ j : Fin k, B.code i ⟨receiver i,j⟩ • H (receiver i) j := by
  dsimp only
  rw [siteSum_eq]
  simp [Incidence.masterRows,fromCode,bind]

/-- An independent program can use its true smooth cutoffs from the
preselected countable incidence menu. Both the marked detection and the
closed-support activity count refer to those installed functions. -/
theorem exists_preselected_siteMenu {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    {Color : Type*} [Fintype Color] :
    ∃ menu : Set (S → M → ℝ), menu.Countable ∧
      ∀ (K U : S → Set M) (Z : Set M) (color : S → Color) (w : M → Fin q → ℝ),
      (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i) → Z ⊆ ⋃ i, K i →
      (∀ i x, x ∈ K i → w x (target i) ≠ 0) →
      (∀ i j, i ≠ j → color i = color j → Disjoint (K i) (K j)) →
      ∃ f ∈ menu, (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f i) ∧ K i ⊆ interior {x | f i x = 1} ∧
          tsupport (f i) ⊆ U i) ∧
        (∀ x, (activeSiteNames f x).card ≤ Fintype.card Color) ∧
        ∀ (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ),
          ∀ x ∈ Z, ∃ i, w x i * (fromCode D target f receiver C V).siteSum i x ≠ 0 := by
  obtain ⟨menu,hc,choose⟩ := existsPreselectedDetectableColoredSites (D := S) (M := M)
    (C := Color) (N := Fin q) I
  refine ⟨menu,hc,?_⟩
  intro K U Z color w hK hZ hw hcolor
  obtain ⟨f,hf,hreg,hd,hcard⟩ := choose K U Z target color w hK hZ hw hcolor
  refine ⟨f,hf,hreg,hcard,?_⟩
  intro C V x hx
  simpa only [fromCode, siteSum_eq] using hd x hx

def groupEmbedding (a : Fin 2) : Fin k ↪ Mode k := ⟨fun j => ⟨a,j⟩, fun _ _ h =>
  congrArg (fun x : Mode k => x.2) h⟩

theorem liveGroups_eq_map (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (i : Fin q) : axisModes (fromCode D target χ receiver C V) i =
      (Finset.univ.filter fun j => C.mulVec (V i) j ≠ 0).map (groupEmbedding (receiver i)) := by
  ext p
  rcases p with ⟨a,j⟩
  simp only [axisModes,fromCode,bind,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  by_cases h : receiver i = a
  · subst a
    simp only [ite_true, eq_self]
    constructor
    · intro hz
      exact ⟨j,hz,rfl⟩
    · rintro ⟨b,hb,eq⟩
      have e : b = j := congrArg (fun x : Mode k => x.2) eq
      simpa only [← e] using hb
  · simp only [h, ite_false,ne_self_iff_false,false_iff,not_exists]
    rintro b ⟨_,eq⟩
    exact h (congrArg Sigma.fst eq)

/-- One common code of distance thirteen controls the actual number of
active groups for each nonzero detector vector, even when the code has
zero entries and multiple axes select the same family. -/
theorem exists_code_with_live_groups (m : ℕ) :
    ∃ C : Matrix (Fin (m+12)) (Fin m) ℝ, CodeMinorsNonzero C ∧
      ∀ (D' : FourPartData O R (Fin q) (Mode (m+12)) S M)
        (V : Fin q → Fin m → ℝ) (i : Fin q), V i ≠ 0 →
        13 ≤ (axisModes (fromCode D' target χ receiver C V) i).card := by
  obtain ⟨C,hC,hdist⟩ := exists_thirteen_nonzero_code m
  refine ⟨C,hC,?_⟩
  intro D' V i hi
  rw [liveGroups_eq_map, Finset.card_map]
  exact hdist _ hi

/-- Prospective per-axis support only. Numerical rows chosen for this
finite menu can subsequently be consumed by any actual detector whose
nonzero outputs are contained in the specified coordinates. -/
def supportMenu (allowed : Fin q → Finset (Fin k)) :
    FourPartData O R (Fin q) (Mode k) S M :=
  { D with axes := Finset.univ
           modes := Finset.univ
           code := fun i l => if receiver i = l.1 ∧ l.2 ∈ allowed i then 1 else 0 }

omit [Fintype S] in
theorem active_supportMenu (allowed : Fin q → Finset (Fin k)) (i : Fin q) (p : Mode k × Fin 3) :
    p ∈ TerminalFourierData.activeMasterLabels (supportMenu D receiver allowed) i ↔
      receiver i = p.1.1 ∧ p.1.2 ∈ allowed i := by
  simp [supportMenu,TerminalFourierData.activeMasterLabels]

/-- The same elected characters still separate the installed nonzero
outputs after site selection and support shrinkage. -/
theorem restrict_to_code {P : Type*} {F : M → Type*} [Fintype P]
    (T : TerminalFourierData P R (Mode k) M F) (allowed : Fin q → Finset (Fin k))
    (h : T.RowSeparation (supportMenu D receiver allowed))
    (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (hallowed : ∀ i j, C.mulVec (V i) j ≠ 0 → j ∈ allowed i) :
    T.RowSeparation (fromCode D target χ receiver C V) := by
  have sub (i : Fin q) :
      (TerminalFourierData.activeMasterLabels (fromCode D target χ receiver C V) i : Set (Mode k × Fin 3)) ⊆
      (TerminalFourierData.activeMasterLabels (supportMenu D receiver allowed) i : Set (Mode k × Fin 3)) := by
    intro p hp
    obtain ⟨hf,hc⟩ := (active_iff_code D target χ receiver C V i p).mp hp
    exact (active_supportMenu D receiver allowed i p).mpr ⟨hf,hallowed i _ hc⟩
  exact ⟨fun i hi => (h.master i hi).mono (sub i),
    fun i hi p hp b hb => h.masterOpp i hi p (sub i hp) b (sub i hb),h.residual,h.residualOpp⟩

/-- A proposed linear relation in the installed slow row table has
precisely the two actual incidence outputs, with the original shared-site
amplitudes, in the same code matrix. -/
theorem combination_boundRows (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (baseline : Fin q → Matrix (Fin n) (Fin n) ℝ) (diag : Fin q → ℝ)
    (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ) (x : M) (t : Fin q → ℝ) :
    let B := fromCode D target χ receiver C V
    Incidence.combination (fun i => diag i • baseline i + (B.masterAmplitude * B.siteSum i x) •
        ∑ l : Fin k, B.code i ⟨receiver i,l⟩ • H (receiver i) l) t =
      Incidence.combination baseline (fun i => diag i * t i) +
      ∑ a, Incidence.combination (H a)
        (C.mulVec (actualMasterOutput receiver (fun i => B.siteSum i x) V B.masterAmplitude t a)) := by
  dsimp only
  simp_rw [← masterRows_apply D target χ receiver C V baseline diag H x]
  simp_rw [siteSum_eq]
  exact combination_masterRows_eq ..

/-- Recover the real detector vector of each receiving axis from the
single finite parameter elected by the countable-host construction. -/
def detectorVector (p : Fin (q*m) → ℝ) (i : Fin q) (t : Fin m) : ℝ := p (finProdFinEquiv (i,t))

/-- The actual two-family aggregate is the upstream parameter equation
evaluated with the shared site amplitudes and the same pulse diagonal. -/
theorem detector_eq_aggregate {Y : Type*} (loc : Y → M)
    (w diag : Y → Fin q → ℝ) (a : Fin 2) (p : Fin (q*m) → ℝ) (y : Y) :
    detectorCodeEquation (fun i t => if receiver i = a then
      (w t i / diag t i) * siteAmplitude target χ i (loc t) else 0) (p,y) =
    aggregate receiver (diag y) (fun i => siteAmplitude target χ i (loc y))
      (detectorVector p) (w y) a := by
  funext b
  simp only [detectorCodeEquation,aggregate,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : receiver i = a <;> simp [h,detectorVector,div_mul_eq_mul_div]

/-- After selecting the same material site amplitudes, one actual real
parameter detects all the nominated points on all supplied hosts. An
eligible positive site and its nonzero relation weight give the true
active coordinate of the theorem on each host. -/
theorem exists_detecting_site_vectors {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    {J : Type*} [Countable J] (F Y : J → Type*) [∀ j, NormedAddCommGroup (F j)]
    [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
    [∀ j, TopologicalSpace (Y j)] [∀ j, ChartedSpace (F j) (Y j)]
    [∀ j, IsManifold 𝓘(ℝ,F j) ∞ (Y j)] [∀ j, SecondCountableTopology (Y j)]
    (hχ : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (χ s)) (hpos : ∀ s x, 0 ≤ χ s x)
    (loc : ∀ j, Y j → M) (hloc : ∀ j, ContMDiff 𝓘(ℝ,F j) I ∞ (loc j))
    (w diag : ∀ j, Y j → Fin q → ℝ)
    (hrel : ∀ j i, ContMDiff 𝓘(ℝ,F j) 𝓘(ℝ,ℝ) ∞ (fun y => w j y i / diag j y i))
    (Z : ∀ j, Set (Y j)) (eligible : ∀ j y, y ∈ Z j → ∃ s,
      w j y (target s)/diag j y (target s) ≠ 0 ∧ 0 < χ s (loc j y))
    (hdim : ∀ j, Module.finrank ℝ (F j) < m)
    (region : Set (Fin (q*m) → ℝ)) (hregion : 0 < MeasureTheory.volume region) :
    ∃ p ∈ region, ∀ j y, y ∈ Z j → ∃ a : Fin 2,
      aggregate receiver (diag j y) (fun i => siteAmplitude target χ i (loc j y))
        (detectorVector p) (w j y) a ≠ 0 := by
  let c (a : Fin 2) (j : J) (i : Fin q) (y : Y j) := if receiver i = a then
    (w j y i / diag j y i) * siteAmplitude target χ i (loc j y) else 0
  have hc (a : Fin 2) (j : J) (i : Fin q) : ContMDiff 𝓘(ℝ,F j) 𝓘(ℝ,ℝ) ∞ (c a j i) := by
    by_cases h : receiver i = a
    · simpa [c,h,Pi.mul_def,Function.comp_def] using (hrel j i).mul ((siteAmplitude_contMDiff target χ hχ i).comp (hloc j))
    · simpa [c,h] using (contMDiff_const (I := 𝓘(ℝ,F j)) (I' := 𝓘(ℝ,ℝ)) (M := Y j) (c := (0:ℝ)))
  have live (j : J) (y : Y j) (hy : y ∈ Z j) : (∃ i, c 0 j i y ≠ 0) ∨ (∃ i, c 1 j i y ≠ 0) := by
    obtain ⟨s,hs,hf⟩ := eligible j y hy
    have hz := (hf.trans_le (site_le_siteAmplitude target χ hpos s (loc j y))).ne'
    have act : c (receiver (target s)) j (target s) y ≠ 0 := by simpa [c] using mul_ne_zero hs hz
    have sides (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases sides (receiver (target s)) with h | h
    · exact Or.inl ⟨target s,h ▸ act⟩
    · exact Or.inr ⟨target s,h ▸ act⟩
  obtain ⟨p,hp,det⟩ := (commonCodeOnCountablyManyDetectorHosts F Y (c 0) (c 1)
    (hc 0) (hc 1) Z live hdim).2 region hregion
  refine ⟨p,hp,?_⟩
  intro j y hy
  by_contra! h
  apply det j y hy
  constructor <;> rw [detector_eq_aggregate target χ receiver] <;> apply h

section Election
variable {Private Names : Fin 2 → Type*} [∀ a, Fintype (Private a)] [∀ a, Fintype (Names a)]
    {Shift : Type*} [NormedAddCommGroup Shift] [NormedSpace ℝ Shift]

/-- Elect once for the prospective finite supports. Site selection and
real detector vectors may follow the integer election. They retain their
exact code entries and need only use groups admitted on the actual axis.
The full paper's initial feasible joint window is an explicit input. -/
theorem elect_for_site_codes {B : Type*} [Fintype B] {Fib : M → Type*}
    (hn : 100 ≤ n)
    (data : FourPartData O (OldLabel n) (Fin q) (Mode k) S M)
    (allowed : Fin q → Finset (Fin k))
    (template : ∀ a, Matrix (Names a) (ElementarySlot (fun _ => Fin k) Private a) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays
       (ElementarySlot (fun _ => Fin k) Private) Names (fun _ => Fin (Width n)) × Shift))
    (hW : IsOpen W) (seed : HasNumericalSeed n template W) (Nmin : Fin 2 → ℕ)
    (den : B → Shift →L[ℝ] ℝ) (hden : ∀ t, den t ≠ 0) :
    ∃ (N₁ N₂ : ℕ) (A : Matrix (OldLabel n) (Register n) ℤ) (N : Fin 2 → ℕ)
      (a : ∀ i, ElementarySlot (fun _ => Fin k) Private i × Fin (Width n) → ℤ)
      (b : ∀ i, Matrix (Names i) (Fin (Width n)) ℤ) (s : Shift),
      0 < N₁ ∧ 0 < N₂ ∧ ElectedOldRowTests n A ∧ (∀ i, 0 < N i ∧ Nmin i ≤ N i) ∧
      ((fun i j => (A i j : ℝ) / Sum.elim (fun _ => (N₁ : ℝ)) (fun _ => (N₂ : ℝ)) i),
        ((fun i => scaledIntegerVector (a i) (N i)),
          fun i (ij : Names i × Fin (Width n)) => (b i ij.1 ij.2 : ℝ) / N i), s) ∈ W ∧
      (∀ i t j, (b i t j : ℚ) / N i = ∑ r, template i t r * ((a i (r,j) : ℚ) / N i)) ∧
      (∀ t, den t s ≠ 0) ∧
      ∀ (T : TerminalFourierData (Register n) (OldLabel n) (Mode k) M Fib)
        (target : S → Fin q) (χ : S → M → ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ),
        (∀ i j, C.mulVec (V i) j ≠ 0 → j ∈ allowed i) →
        (withElectedRows T Sigma.fst (firstSlot (Private := Private)) secondSlot register A a).RowSeparation
          (fromCode data target χ receiver C V) := by
  let base : TerminalFourierData (Register n) (OldLabel n) (Mode k) M (fun _ => ℝ) :=
    ⟨0,0,0,0,0,0⟩
  let plan := supportMenu data receiver allowed
  obtain ⟨N₁,N₂,A,N,a,b,s,h₁,h₂,hA,hN,hw,hexact,hd,_,hsep⟩ :=
    elect_separated_rows Sigma.fst (firstSlot (Private := Private)) secondSlot
      (fun _ => registerCoordinate hn) register (by omega) base plan template W hW seed
      Nmin den hden (fun i _ => public_slot_injective (axisModes plan i)) (by
        intro i _ p hp b hb
        exact ((active_supportMenu data receiver allowed i p).mp hp).1.symm.trans
          ((active_supportMenu data receiver allowed i b).mp hb).1)
  refine ⟨N₁,N₂,A,N,a,b,s,h₁,h₂,hA,hN,hw,hexact,hd,?_⟩
  intro T target χ C V hallowed
  apply restrict_to_code data target χ receiver _ allowed _ C V hallowed
  exact ⟨hsep.master,hsep.masterOpp,hsep.residual,hsep.residualOpp⟩

end Election

#print axioms siteSum_eq
#print axioms active_iff_code
#print axioms actual_same_owner
#print axioms masterRows_apply
#print axioms exists_preselected_siteMenu
#print axioms liveGroups_eq_map
#print axioms exists_code_with_live_groups
#print axioms active_supportMenu
#print axioms restrict_to_code
#print axioms detector_eq_aggregate
#print axioms exists_detecting_site_vectors
#print axioms combination_boundRows
#print axioms elect_for_site_codes

end CriticalEmbedding.Installation.SiteCodeMenu
