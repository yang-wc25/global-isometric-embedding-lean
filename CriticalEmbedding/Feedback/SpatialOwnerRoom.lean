import CriticalEmbedding.Feedback.SpatialRawIntegerPacket
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-! The original primary mask need not vanish everywhere outside its
owner window. The folded double does vanish there. Intersect the actual
closed receiving ball with the owner window only for placement. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {idx M Cut S : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

namespace RegisteredGridSpectrum

variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (site : MixedPhysicalSite Letter idx n M) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
  {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)

/-- The point supporting either ordered reading is in the body of
the unique primary letter. This uses the actual primary enumeration. -/
private theorem owner_double_support {L : MixedPhysicalSite Letter idx n M}
    (P : MixedPrimaryCover L U)
    (primary : ∀ a, P.primary a = Sum.inl a.val)
    (s : Fin U.weight.count)
    (b : idx) (z u v : CriticalEmbedding.E n) (target : z ∈ (L.chart b).target)
    (active : foldedIntegerSource (L.forcing U U U 0 b u v z)
      (Finsupp.single (Sum.inl s.val) 2) ≠ 0) :
    (L.chart b).symm z ∈ (L.chart (P.source s)).symm '' P.body s := by
  classical
  let key := (Sum.inl s.val : Letter)
  let row := Finsupp.single key (2 : ℤ)
  obtain ⟨O,op,inside,hz,read⟩ := exists_local_primary_palette L U P b z target
  have spec := physicalGrid_source_spectrum L U U U 0 P (fun _ : Unit ↦ b)
    (fun _ ↦ O) (fun _ ↦ op) (fun _ ↦ inside) (by simp) (by simp) () z hz u v
  have member : row ∈ integerPrimaryWords (fourierCellPrimaryPalette L U P b O) 2 := by
    by_contra absent
    have flipped : -row ∉ integerPrimaryWords (fourierCellPrimaryPalette L U P b O) 2 :=
      fun yes ↦ absent (by simpa using integerPrimaryWords_neg yes)
    obtain ⟨p,q⟩ := spec row absent
    obtain ⟨p',q'⟩ := spec (-row) flipped
    change foldedIntegerSource (L.forcing U U U 0 b u v z) row ≠ 0 at active
    have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
    simp [p,p',q,q'] at present
  have used : key ∈ row.support := Finsupp.mem_support_iff.mpr (by simp [row])
  obtain ⟨a,eq,hit⟩ := read key ((integerPrimaryWords_support_mass member).1 used)
  have same : a = s := Fin.ext (Sum.inl.inj ((primary a).symm.trans eq))
  subst a
  exact hit

/-- Use the full receiver in the grid chart and the closed window
in the primary chart. This set is independent of the two returned fields. -/
def ownerRoom (site : MixedPhysicalSite Letter idx n M) (owner grid : idx)
    (ball : Set (CriticalEmbedding.E n)) :=
  (site.chart owner) '' (site.window owner ∩ (site.chart grid).symm '' ball)

theorem owner_room_geometry (owner grid : idx) (ball : Set (CriticalEmbedding.E n))
    (compact : IsCompact ball) (inside : ball ⊆ (site.chart grid).target) :
    let e := site.chart owner
    let K := ownerRoom site owner grid ball
    IsCompact K ∧ K ⊆ e.target ∧
      e.symm '' K = site.window owner ∩ (site.chart grid).symm '' ball := by
  intro e K
  let A := site.window owner ∩ (site.chart grid).symm '' ball
  have dom : A ⊆ e.source := fun _ hx ↦ site.inside owner hx.1
  have closed : IsCompact A :=
    (site.closed owner).isCompact.inter_right (compact.image_of_continuousOn
      ((site.chart grid).continuousOn_symm.mono inside)).isClosed
  refine ⟨closed.image_of_continuousOn (e.continuousOn.mono dom),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (dom hx)
  · apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [e.left_inv (dom hx)]
      exact hx
    · intro x hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (dom hx)⟩

#print axioms owner_room_geometry

/-- The genuine owner principal, with unaltered pullback of the grid
partition, vanishes outside the closed receiver. Neither the return
support nor the mask is restricted to the narrow folded body. -/
theorem owner_double_exterior
    (s : Fin U.weight.count) (c : Cut)
    (ball : Set (CriticalEmbedding.E n))
    (primary : ∀ a, cover.primary a = Sum.inl a.val)
    (placed : (site.chart (cover.source s)).symm '' cover.body s ⊆ site.window (cover.source s))
    (caught : tsupport (G.partition c) ⊆ (site.chart (G.origin c)).symm '' ball) :
    let L := site.withMaterialPhases phase wave
    let owner := cover.source s
    let e := site.chart owner
    let k := U.carriers (L.phase owner) (L.wavelength owner)
    let row := Finsupp.single (Sum.inl s.val : Letter) (2:ℤ)
    let source := fun y ↦ G.partition c (e.symm y)
    let rows := quarticFoldedSourceRows j k k k e e row 0 source
    ∀ y ∈ e.target, y ∉ ownerRoom site owner (G.origin c) ball →
      ∀ a b, integerReturnPrincipal j rows a b y = 0 := by
  intro L owner e k row source rows y target off a b
  by_cases zero : source y = 0
  · have killed : rows.1 y = 0 ∧ rows.2 y = 0 := by
      simp [rows,quarticFoldedSourceRows,zero]
    simp [integerReturnPrincipal,killed.1,killed.2]
  have hit : e.symm y ∈ (site.chart (G.origin c)).symm '' ball :=
    caught (subset_tsupport (G.partition c : M → ℝ) zero)
  have vanish (u v : CriticalEmbedding.E n) :
      foldedIntegerSource (L.forcing U U U 0 owner u v y) row = 0 := by
    by_contra active
    have support := owner_double_support cover primary s owner y u v target active
    exact off ⟨e.symm y,⟨placed support,hit⟩,e.right_inv target⟩
  have read := quarticFoldedSourceRows_principal j k k k e e row 0 source y a b
  let deriv := fderiv ℝ ((e : M → CriticalEmbedding.E n) ∘ (e.symm : CriticalEmbedding.E n → M)) y
  have eq : integerReturnPrincipal j rows a b y =
      (source y:ℂ) * (foldedIntegerSource (L.forcing U U U 0 owner (deriv a) (deriv b) y) row +
        foldedIntegerSource (L.forcing U U U 0 owner (deriv b) (deriv a) y) row) / 2 := by
    simpa only [rows,MixedPhysicalSite.forcing,Function.comp_apply,e.right_inv target,k,deriv] using read
  rw [eq,vanish,vanish,add_zero,mul_zero,zero_div]

#print axioms owner_double_exterior
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
