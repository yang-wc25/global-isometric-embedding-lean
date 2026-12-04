module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular

/-! A countable library of actual smooth masks can be chosen before any later
compact buffer or raw parameter is specified (manuscript lines 634–636, 1232–1239). -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set TopologicalSpace Function Manifold
open scoped ContDiff

private def basisUnion {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (t : Finset (countableBasis X)) : Set X := ⋃ i ∈ t, (i : Set X)

private theorem isOpen_basisUnion {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (t : Finset (countableBasis X)) : IsOpen (basisUnion t) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_of_mem_countableBasis i.property

private theorem existsBufferedBasisUnion {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [RegularSpace X]
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ t : Finset (countableBasis X), K ⊆ basisUnion t ∧ closure (basisUnion t) ⊆ U ∧
      IsCompact (closure (basisUnion t)) := by
  classical
  obtain ⟨V, hV, hKV, hVU, hcompact⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  let B := {i : countableBasis X | (i : Set X) ⊆ V}
  have hcover : K ⊆ ⋃ i ∈ B, (i : Set X) := by
    intro x hx
    obtain ⟨G, hG, hxG, hGV⟩ :=
      (isBasis_countableBasis X).exists_subset_of_mem_open (hKV hx) hV
    exact mem_iUnion₂.mpr ⟨⟨G, hG⟩, hGV, hxG⟩
  obtain ⟨s, hsB, hsfin, hKs⟩ := hK.elim_finite_subcover_image
    (fun i (_ : i ∈ B) => isOpen_of_mem_countableBasis i.property) hcover
  let t := hsfin.toFinset
  have hKt : K ⊆ basisUnion t := by
    simpa only [basisUnion, t, Finite.mem_toFinset] using hKs
  have htV : basisUnion t ⊆ V := by
    intro x hx
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp hx
    exact hsB (hsfin.mem_toFinset.mp hit) hxi
  exact ⟨t, hKt, (closure_mono htV).trans hVU, hcompact.of_isClosed_subset isClosed_closure
    (closure_mono htV)⟩

/-- A single countable set of smooth compactly supported `[0,1]`-valued masks
serves every compact-in-open pair. The selected mask is identically one on a
neighborhood of the compact set; its closed support is contained in the open
set. No nonempty, orientation, frame or coordinate choice is required of each
later compact set. -/
theorem existsCountableSmoothCutoffLibrary {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [SecondCountableTopology M] :
    ∃ C : Set (M → ℝ), C.Countable ∧
      (∀ f ∈ C, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ range f ⊆ Icc 0 1 ∧ HasCompactSupport f) ∧
      ∀ K U : Set M, IsCompact K → IsOpen U → K ⊆ U →
        ∃ f ∈ C, K ⊆ interior {x | f x = 1} ∧ tsupport f ⊆ U := by
  classical
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let B := Finset (countableBasis M)
  let L := {t : B × B // closure (basisUnion t.1) ⊆ basisUnion t.2 ∧
    IsCompact (closure (basisUnion t.2))}
  choose f hsmooth hbounded hsupp hone using fun t : L =>
    exists_contMDiff_support_eq_eq_one_iff (n := ⊤) I (isOpen_basisUnion t.val.2)
      (isClosed_closure (s := basisUnion t.val.1)) t.property.1
  refine ⟨range f, countable_range f, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨hsmooth t, hbounded t, ?_⟩
    change IsCompact (closure (support (f t)))
    rw [hsupp t]
    exact t.property.2
  · intro K U hK hU hKU
    obtain ⟨s, hKs, hsU, hcs⟩ := existsBufferedBasisUnion K U hK hU hKU
    obtain ⟨t, hKt, htS, _⟩ :=
      existsBufferedBasisUnion K (basisUnion s) hK (isOpen_basisUnion s) hKs
    let ℓ : L := ⟨(t, s), ⟨htS, hcs⟩⟩
    refine ⟨f ℓ, mem_range_self ℓ, hKt.trans (interior_maximal ?_ (isOpen_basisUnion t)), ?_⟩
    · intro x hx
      exact (hone ℓ x).mp (subset_closure hx)
    · change closure (support (f ℓ)) ⊆ U
      rw [hsupp ℓ]
      exact hsU

/-- For fixed finite names one can elect a countable layout library before
the compact cores, support neighborhoods or function-dependent assignments
are specified. Disjoint output neighborhoods give disjoint closed supports. -/
theorem existsCountableNamedMaskLayouts {D E H M : Type*} [Finite D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [SecondCountableTopology M] :
    ∃ menu : Set (D → M → ℝ), menu.Countable ∧
      (∀ f ∈ menu, ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i) ∧ range (f i) ⊆ Icc 0 1 ∧
        HasCompactSupport (f i)) ∧
      ∀ K U : D → Set M, (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i) →
        ∃ f ∈ menu, (∀ i, K i ⊆ interior {x | f i x = 1} ∧ tsupport (f i) ⊆ U i) ∧
          ∀ i j, Disjoint (U i) (U j) → Disjoint (tsupport (f i)) (tsupport (f j)) := by
  classical
  obtain ⟨C, hC, hregular, hchoice⟩ := existsCountableSmoothCutoffLibrary (M := M) I
  letI : Countable C := hC.to_subtype
  let assemble (fq : D → C) := fun i => (fq i : M → ℝ)
  refine ⟨range assemble, countable_range assemble, ?_, ?_⟩
  · rintro _ ⟨fq, rfl⟩ i
    exact hregular (fq i) (fq i).property
  · intro K U hKU
    choose f hfC hinner hsupp using fun i =>
      hchoice (K i) (U i) (hKU i).1 (hKU i).2.1 (hKU i).2.2
    let fq : D → C := fun i => ⟨f i, hfC i⟩
    exact ⟨f, ⟨fq, rfl⟩, fun i => ⟨hinner i, hsupp i⟩,
      fun i j h => h.mono (hsupp i) (hsupp j)⟩

#print axioms existsCountableSmoothCutoffLibrary
#print axioms existsCountableNamedMaskLayouts

end CriticalEmbedding.Coefficients.Continuation
