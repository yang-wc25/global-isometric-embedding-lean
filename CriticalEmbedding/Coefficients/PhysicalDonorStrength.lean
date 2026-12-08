import CriticalEmbedding.Coefficients.RewrittenProtectedSites

/-! The model left multiplier interpolates the two inverse strengths.
It uses the original outer donor selectors. Reciprocal interpolation
keeps its limiting multiplier within 1/C across the whole transition. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Function Set Manifold Incidence Incidence.ActualCopies Incidence.MasterGroup Incidence.BaselineBlocks
  Incidence.FundedBaseline Incidence.OldRows Incidence.OldClassification Incidence.FundedGraph
  Incidence.FundedInventory Incidence.PhysicalRegister DenseRewrittenFunding DenseFundedCharacters Continuation
open scoped Classical BigOperators ContDiff Topology

/-- At the midpoint of a switch, the reciprocal of the affine
interpolation of the strengths fails every eventual K/C estimate
against the prescribed limiting multiplier. -/
theorem affineDonorStrength_fails_inverse_estimate (K threshold : ℝ) :
    ∃ C : ℝ, 1≤C ∧ threshold≤C ∧ K/C < |(1 + (C-1)*(1/2 : ℝ))⁻¹ - (1-1/2)| := by
  let C := 10*(|K|+|threshold|+1)
  have h₁ : 10≤C := by dsimp [C]; linarith [abs_nonneg K,abs_nonneg threshold]
  have ht : threshold≤C := by dsimp [C]; linarith [abs_nonneg K,abs_nonneg threshold,le_abs_self threshold]
  have hC : 0<C := by linarith
  have hsmall : K/C ≤ 1/10 := (div_le_iff₀ hC).mpr (by
    dsimp [C]; linarith [le_abs_self K,abs_nonneg threshold])
  have hden : 0<1+(C-1)*(1/2:ℝ) := by linarith
  have hinv : (1+(C-1)*(1/2:ℝ))⁻¹ ≤ 1/5 := by
    rw [← one_div,div_le_iff₀ hden]
    linarith
  refine ⟨C,by linarith,ht,?_⟩
  rw [abs_of_nonpos (by linarith)]
  linarith

variable {S M E H : Type*} [Fintype S] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {q : ℕ}

def donorFraction (ds : S → M → ℝ) (target : S → Fin q) (i : Fin q) (x : M) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s => target s=i), (1-ds s x)

def physicalLeftMultiplier (ds : S → M → ℝ) (target : S → Fin q) (C : ℝ) (i : Fin q) (x : M) : ℝ :=
  1-donorFraction ds target i x+donorFraction ds target i x/C

def physicalDonorWeight (ds : S → M → ℝ) (target : S → Fin q) (C : ℝ) (i : Fin q) (x : M) : ℝ :=
  (physicalLeftMultiplier ds target C i x)⁻¹

theorem donorFraction_range (ds : S → M → ℝ) (hd : ∀ s, range (ds s) ⊆ Icc 0 1)
    (target : S → Fin q) (i : Fin q) (x : M) : donorFraction ds target i x ∈ Icc 0 1 := by
  have h (s : S) := hd s (mem_range_self x)
  exact ⟨Finset.prod_nonneg (fun s _ => sub_nonneg.mpr (h s).2),
    Finset.prod_le_one₀ (fun s _ => sub_nonneg.mpr (h s).2) (fun s _ => sub_le_self _ (h s).1)⟩

theorem donorFraction_smooth (ds : S → M → ℝ) (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds s))
    (target : S → Fin q) (i : Fin q) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (donorFraction ds target i) := by
  let t := Finset.univ.filter (fun s => target s=i)
  change ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ∏ s ∈ t, (1-ds s x))
  induction t using Finset.induction_on with
  | empty => simpa using (contMDiff_const : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M => (1 : ℝ)))
  | @insert j t hj ih =>
    have term : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x : M => 1-ds j x) := contMDiff_const.sub (hd j)
    simpa only [Finset.prod_insert hj,Pi.mul_def] using term.mul ih

theorem physicalLeftMultiplier_pos (ds : S → M → ℝ) (hd : ∀ s, range (ds s) ⊆ Icc 0 1)
    (target : S → Fin q) {C : ℝ} (hC : 0<C) (i : Fin q) (x : M) : 0<physicalLeftMultiplier ds target C i x := by
  obtain ⟨h0,h1⟩ := donorFraction_range ds hd target i x
  by_cases h : donorFraction ds target i x=0
  · simp [physicalLeftMultiplier,h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1) (div_pos (lt_of_le_of_ne h0 (Ne.symm h)) hC)

theorem physicalDonorWeight_smooth (ds : S → M → ℝ) (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds s))
    (hr : ∀ s, range (ds s) ⊆ Icc 0 1) (target : S → Fin q) {C : ℝ} (hC : 0<C) (i : Fin q) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (physicalDonorWeight ds target C i) := by
  have h := donorFraction_smooth ds hd target i
  exact ((contMDiff_const.sub h).add (h.div_const C)).inv₀ (fun x => (physicalLeftMultiplier_pos ds hr target hC i x).ne')

theorem inverse_physicalDonorWeight_uniform (ds : S → M → ℝ) (hd : ∀ s, range (ds s) ⊆ Icc 0 1)
    (target : S → Fin q) {C : ℝ} (hC : 0<C) (i : Fin q) (x : M) :
    |(physicalDonorWeight ds target C i x)⁻¹-(1-donorFraction ds target i x)| ≤ 1/C := by
  have h := donorFraction_range ds hd target i x
  rw [physicalDonorWeight,inv_inv,physicalLeftMultiplier,add_sub_cancel_left,
    abs_of_nonneg (div_nonneg h.1 hC.le)]
  exact div_le_div_of_nonneg_right h.2 hC.le

theorem multiplier_times_weight (ds : S → M → ℝ) (hd : ∀ s, range (ds s) ⊆ Icc 0 1)
    (target : S → Fin q) {C : ℝ} (hC : 0<C) (i : Fin q) (x : M) :
    physicalLeftMultiplier ds target C i x * physicalDonorWeight ds target C i x = 1 :=
  mul_inv_cancel₀ (physicalLeftMultiplier_pos ds hd target hC i x).ne'

theorem physicalDonorWeight_on_mark (ds : S → M → ℝ) (target : S → Fin q) (C : ℝ) (s : S) (x : M)
    (hs : ds s x=1) : physicalDonorWeight ds target C (target s) x=1 := by
  have h : donorFraction ds target (target s) x=0 := Finset.prod_eq_zero
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s,rfl⟩) (by rw [hs,sub_self])
  simp [physicalDonorWeight,physicalLeftMultiplier,h]

theorem physicalDonorWeight_on_good {N Q T : Type*} (ds : S → M → ℝ) (target : S → Fin q)
    (name : Fin q ≃ DuplicateName N Q T) (C : ℝ) (g : DuplicateGroup Q T) (b : Fin 2) (i : Fin q)
    (hslot : copyOf (name i)=some (g,b)) (x : M) (hx : x∈goodCopy (fun s => tsupport (ds s)) target name g b) :
    physicalDonorWeight ds target C i x=C := by
  have hfull : donorFraction ds target i x=1 := by
    unfold donorFraction
    apply Finset.prod_eq_one
    intro s hs
    have target_eq := (Finset.mem_filter.mp hs).2
    have zero : ds s x = 0 := by
      by_contra h
      exact hx ⟨s,subset_tsupport _ h,by simpa only [target_eq] using hslot⟩
    simp [zero]
  simp [physicalDonorWeight,physicalLeftMultiplier,hfull,one_div]

section Installed

variable {n : ℕ} {pos : 0<n} {I₀ R U : Type*} [Fintype I₀] [Fintype R] [Fintype U]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The very same protected partition can pay the reciprocal
interpolation, including the vanishing derivative on the paid pieces. -/
theorem ClosedCopyPrograms.physical_weights (name : Fin q ≃ FullPositions n pos I₀)
    (K : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (copies : ClosedCopyPrograms name K d ds) :
    let Z := fun s => tsupport (ds s)
    ∃ ψ : (g : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))) →
        SmoothPartitionOfUnity (Fin 2) I M (typeSites Z upperSiteLabel (fundedReceiver name) g.1),
      ∀ g, (ψ g).IsSubordinate (goodCopy Z upperSiteLabel name g) ∧
      ∀ (F : M → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ F → support F ⊆ typeSites Z upperSiteLabel (fundedReceiver name) g.1 →
        (∀ b, ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ψ g b x • F x) ∧
          tsupport (fun x => ψ g b x • F x) ⊆ goodCopy Z upperSiteLabel name g b) ∧
        (∀ x, ∑ b, ψ g b x • F x = F x) ∧
        ∀ (slot : Fin 2 → Fin q), (∀ b, copyOf (name (slot b)) = some (g,b)) → ∀ C : ℝ,
          (∀ x, ∑ b, physicalDonorWeight ds upperSiteLabel C (slot b) x • (ψ g b x • F x) = C • F x) ∧
          ∀ b x, (mvfderiv I (physicalDonorWeight ds upperSiteLabel C (slot b)) x).smulRight (ψ g b x • F x) = 0 := by
  intro Z
  obtain ⟨ψ,hψ⟩ := ClosedCopyPrograms.partitions (I := I) name K d ds copies
  refine ⟨ψ,fun g => ⟨(hψ g).1,?_⟩⟩
  intro F hF hsup
  obtain ⟨pieces,hsum,_⟩ := (hψ g).2 F hF hsup
  refine ⟨pieces,hsum,?_⟩
  intro slot hslot C
  let w (b : Fin 2) := physicalDonorWeight ds upperSiteLabel C (slot b)
  have good (b x) (hx : x∈goodCopy Z upperSiteLabel name g b) : w b x=C :=
    physicalDonorWeight_on_good ds upperSiteLabel name C g b (slot b) (hslot b) x hx
  exact ⟨sum_copy_strength_eq (ψ g) (hψ g).1 F hsup w C good,
    copy_strength_differential_term_eq_zero (ψ g) (hψ g).1 F w C
      (goodCopy_open Z (fun _ => isClosed_tsupport _) upperSiteLabel name g) good⟩

theorem InstalledRewrittenSites.physical_weights (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (w : AllCoordinates n pos U R)
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (η : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos name raw w ρ sf θ sw K O d ds η) {C : ℝ} (hC : 0<C) :
    (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (physicalDonorWeight ds upperSiteLabel C i)) ∧
    (∀ s, ∀ x∈tsupport (d s), physicalDonorWeight ds upperSiteLabel C (upperSiteLabel s) x=1) ∧
    (∀ i x, |(physicalDonorWeight ds upperSiteLabel C i x)⁻¹-(1-donorFraction ds upperSiteLabel i x)|≤1/C) ∧
    ∀ i x, physicalLeftMultiplier ds upperSiteLabel C i x * physicalDonorWeight ds upperSiteLabel C i x = 1 :=
  ⟨physicalDonorWeight_smooth ds sites.layout.selector_smooth sites.layout.selector_range upperSiteLabel hC,
    fun s x hx => physicalDonorWeight_on_mark ds upperSiteLabel C s x ((interior_subset : interior {y : M | ds s y = 1} ⊆ {y : M | ds s y = 1}) (sites.layout.selector_plateau s hx)),
    inverse_physicalDonorWeight_uniform ds sites.layout.selector_range upperSiteLabel hC,
    multiplier_times_weight ds sites.layout.selector_range upperSiteLabel hC⟩

end Installed

#print axioms affineDonorStrength_fails_inverse_estimate
#print axioms ClosedCopyPrograms.physical_weights
#print axioms InstalledRewrittenSites.physical_weights

end CriticalEmbedding.Coefficients.FlagStarRows
