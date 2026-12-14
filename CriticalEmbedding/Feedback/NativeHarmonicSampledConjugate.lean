import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-!
# Orient the actual doubled primary on its occupied owner chart

The registered spectrum keeps one of the two opposite words. With
the negative choice the real field is unchanged and the imaginary
field is negated. Compare the complete velocity operators for the two
labels before transferring any jets. Both use the same source chart
and the same phase and wavelength registers.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing Correction.IntegerCarriers
open CriticalEmbedding.Phase1
open scoped ContDiff Topology ComplexConjugate Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {v : ℝ // 0 < v}

/-- The source on the primary owner conjugates in both slots.
The real strain term is therefore identical pointwise. -/
theorem native_sampled_conjugate_rows
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (W : MixedPhysicalWeight κ n M)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X)
    (mask : X → ℝ) (m : κ →₀ ℤ) :
    let phase := fun k => materialIntegerPhase k φ wave
    let ka := W.carriers φ wave
    let rows := fun k => quarticFoldedSourceRows j ka ka ka e e k 0 mask
    rows (-m) = ((rows m).1,-(rows m).2) ∧
    (∀ z, phase (-m) z = conj (phase m z)) ∧
    ∀ u v z : X, integerReturnPrincipal j (rows (-m)) u v z =
        conj (integerReturnPrincipal j (rows m) u v z) ∧
      (phase (-m) z*integerReturnPrincipal j (rows (-m)) u v z).re =
        (phase m z*integerReturnPrincipal j (rows m) u v z).re := by
  intro phase ka rows
  have flip : rows (-m) = ((rows m).1,-(rows m).2) :=
    quarticFoldedSourceRows_neg j ka ka ka e e m 0 mask
  have clock (z : X) : phase (-m) z = conj (phase m z) := by
    simpa only [zero_sub,materialIntegerPhase_zero,mul_one] using materialIntegerPhase_sub m 0 φ wave z
  refine ⟨flip,clock,?_⟩
  intro u v z
  have read : integerReturnPrincipal j (rows (-m)) u v z =
      conj (integerReturnPrincipal j (rows m) u v z) := by
    rw [flip]
    simp [integerReturnPrincipal] <;> ring
  exact ⟨read,by rw [clock,read,← map_mul,Complex.conj_re]⟩

/-- Compare the two full velocity operators at the realized table
entries, including the derivative of the imaginary field. -/
theorem native_sampled_velocity_conjugate
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X)
    (m : κ →₀ ℤ) (U V : M → Y) (su : ContMDiff IM IY ∞ U) (sv : ContMDiff IM IY ∞ V)
    (P R : MixedPhysicalWeight κ n M) (a : Fin P.weight.count) (b : Fin R.weight.count)
    (pos : P.label a = m) (neg : R.label b = -m)
    (pu : P.weight.realField a = U) (pv : P.weight.imagField a = V)
    (ru : R.weight.realField b = U) (rv : R.weight.imagField b = -V) :
    let T := WeightCarrierTable.integer P.weight P.label φ wave
    let T' := WeightCarrierTable.integer R.weight R.label φ wave
    ∀ z : X,
      (fullIntegerVelocityOperators T' e z (some b)).1 = (fullIntegerVelocityOperators T e z (some a)).1 ∧
      (fullIntegerVelocityOperators T' e z (some b)).2 = -(fullIntegerVelocityOperators T e z (some a)).2 := by
  intro T T' z
  let mode : QuarticModeField n M := ⟨U,V,su⟩
  have signed (u : X) (k : Fin (criticalDim n)) :
      weightFourierVelocity R.weight T'.phase e (some b) z u k =
        conj (weightFourierVelocity P.weight T.phase e (some a) z u k) := by
    change demodulatedVelocity (materialIntegerPhase (R.label b) φ wave z)
      (weightChartVelocity e (R.weight.realField b) z u)
      (weightChartVelocity e (R.weight.imagField b) z u) k =
      conj (demodulatedVelocity (materialIntegerPhase (P.label a) φ wave z)
        (weightChartVelocity e (P.weight.realField a) z u)
        (weightChartVelocity e (P.weight.imagField a) z u) k)
    rw [neg,pos,pu,pv,ru,rv]
    exact congrFun (registered_signed_velocity m φ wave mode sv e u k) z
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    have old := congrArg Prod.fst (fullIntegerVelocityOperators_apply T e z u (some a))
    have now := congrArg Prod.fst (fullIntegerVelocityOperators_apply T' e z u (some b))
    refine now.trans (Eq.trans ?_ old.symm)
    ext k
    change (weightFourierVelocity R.weight T'.phase e (some b) z u k).re =
      (weightFourierVelocity P.weight T.phase e (some a) z u k).re
    rw [signed,Complex.conj_re]
  · apply ContinuousLinearMap.ext
    intro u
    have old := congrArg Prod.snd (fullIntegerVelocityOperators_apply T e z u (some a))
    have now := congrArg Prod.snd (fullIntegerVelocityOperators_apply T' e z u (some b))
    change (fullIntegerVelocityOperators T' e z (some b)).2 u =
      -((fullIntegerVelocityOperators T e z (some a)).2 u)
    refine now.trans (Eq.trans ?_ (congrArg (fun y : Y => -y) old.symm))
    ext k
    change -(weightFourierVelocity R.weight T'.phase e (some b) z u k).im =
      -(-(weightFourierVelocity P.weight T.phase e (some a) z u k).im)
    rw [signed,Complex.conj_im]

/-- Transfer the complete table readings on one open patch.
In the comparison table only this column's label and imaginary
field are updated. Its real field, wavelength and all other columns
are left as recorded. -/
theorem native_sampled_conjugate_jets
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X)
    (m : κ →₀ ℤ) (U V : M → Y) (su : ContMDiff IM IY ∞ U) (sv : ContMDiff IM IY ∞ V)
    {O : Set X} (op : IsOpen O) {d : Pos} {J : ℕ} {fee : ℝ}
    (positive : ∀ (out : MixedPhysicalWeight κ n M) (a : Fin out.weight.count),
      let tab := WeightCarrierTable.integer out.weight out.label φ wave
      out.label a = m → out.weight.realField a = U → out.weight.imagField a = V →
      ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
      ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) fee) :
    ∀ (out : MixedPhysicalWeight κ n M) (a : Fin out.weight.count),
      let tab := WeightCarrierTable.integer out.weight out.label φ wave
      out.label a = -m → out.weight.realField a = U → out.weight.imagField a = -V →
      ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
      ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  intro out a tab neg ru rv
  let original : QuarticWeight n M :=
    {out.weight with imagField := Function.update out.weight.imagField a V}
  let prior : MixedPhysicalWeight κ n M := ⟨original,Function.update out.label a m⟩
  have label : prior.label a = m := by
    change Function.update out.label a m a = m
    rw [Function.update_self]
  have field : prior.weight.imagField a = V := by
    change Function.update out.weight.imagField a V a = V
    rw [Function.update_self]
  have paid := positive prior a label ru field
  have signed := native_sampled_velocity_conjugate φ wave e m U V su sv
    prior out a a label neg ru field ru rv
  exact ⟨ForcingJet.congr op Subset.rfl paid.1 (fun z _ => (signed z).1),
    ForcingJet.congr op Subset.rfl (ForcingJet.neg op Subset.rfl paid.2) (fun z _ => (signed z).2)⟩

private theorem sampled_reverse_smooth {V : M → Y} (sv : ContMDiff IM IY ∞ V) :
    ContMDiff IM IY ∞ (-V) ∧ tsupport (-V) = tsupport V := by
  refine ⟨(-ContinuousLinearMap.id ℝ Y).contDiff.contMDiff.comp sv,?_⟩
  have equal : Function.support (-V) = Function.support V := by
    ext x
    simp [Function.mem_support]
  exact congrArg closure equal

variable {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [T2Space M] [CompactSpace M]

/-- Select the original slot from the registered source cell. Every
positive solution of precisely that slot can be used at the selected
orientation, on its own owner chart. The same error tensor, chart,
support and table budget serve either orientation. -/
theorem native_sampled_selected_owner
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (G : RegisteredGridSpectrum site W W W 0 Cut)
    (cover : MixedPrimaryCover site W) (zero : W.weight.mean = 0)
    (named : ∀ i, W.label i = Finsupp.single (Sum.inl i.val) 1)
    (a : Fin G.count)
    (single : (mixedGridLabel G.labels a).support.card ≤ 1)
    (inside : G.body (mixedGridCell G.labels a) ⊆
      (site.chart (G.origin (mixedGridCell G.labels a))).target) :
    let c := mixedGridCell G.labels a
    let m := mixedGridLabel G.labels a
    ∃ slot : Fin W.weight.count,
      let l := (Sum.inl slot.val : ℕ⊕ℕ)
      let p := Finsupp.single l (2:ℤ)
      l ∈ G.palette c ∧ (m = p ∨ m = -p) ∧
      (∃ z ∈ G.body c, ∃ y q, foldedIntegerSource
        (site.forcing W W W 0 (G.origin c) y q z) p ≠ 0) ∧
      ∀ (owner : L) (mask : X → ℝ) (O : Set X), IsOpen O →
      let e := site.chart owner
      let φ := site.phase owner
      let wave := site.wavelength owner
      let ka := W.carriers φ wave
      let principal := fun k y q z =>
        (materialIntegerPhase k φ wave z *
          integerReturnPrincipal j (quarticFoldedSourceRows j ka ka ka e e k 0 mask) y q z).re
      ∀ (U V : M → Y), ContMDiff IM IY ∞ U → ContMDiff IM IY ∞ V →
      ∀ (err : X → ChartForm X),
      (∀ z ∈ O, ∀ y q : X, quarticPacketComponent e y q
        (linearStrain (I:=IM) site.σ site.reference U) z - principal p y q z = err z y q) →
      ∀ (J : ℕ) (d : Pos) (fee : ℝ),
      (∀ (out : MixedPhysicalWeight (ℕ⊕ℕ) n M) (col : Fin out.weight.count),
        let tab := WeightCarrierTable.integer out.weight out.label φ wave
        out.label col = p → out.weight.realField col = U → out.weight.imagField col = V →
        ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some col)).1) fee ∧
        ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some col)).2) fee) →
      ∃ V' : M → Y, ((m = p ∧ V' = V) ∨ (m = -p ∧ V' = -V)) ∧
        ContMDiff IM IY ∞ V' ∧ tsupport V' = tsupport V ∧
        (∀ z ∈ O, ∀ y q : X, quarticPacketComponent e y q
          (linearStrain (I:=IM) site.σ site.reference U) z - principal m y q z = err z y q) ∧
        ∀ (out : MixedPhysicalWeight (ℕ⊕ℕ) n M) (col : Fin out.weight.count),
          let tab := WeightCarrierTable.integer out.weight out.label φ wave
          out.label col = m → out.weight.realField col = U → out.weight.imagField col = V' →
          ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some col)).1) fee ∧
          ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some col)).2) fee := by
  intro c m
  obtain ⟨slot,member,sign,nonzero⟩ := G.quadratic_double_slot cover zero named a single inside
  refine ⟨slot,member,sign,nonzero,?_⟩
  intro owner mask O op e φ wave ka principal U V su sv err solves J d fee positive
  let p := Finsupp.single (Sum.inl slot.val : ℕ⊕ℕ) (2:ℤ)
  have orient : m = p ∨ m = -p := sign
  rcases orient with same | flip
  · rw [same]
    exact ⟨V,Or.inl ⟨rfl,rfl⟩,sv,rfl,solves,positive⟩
  · rw [flip]
    have reversed := sampled_reverse_smooth sv
    refine ⟨-V,Or.inr ⟨rfl,rfl⟩,reversed.1,reversed.2,?_,
      native_sampled_conjugate_jets φ wave e p U V su sv op positive⟩
    intro z hz y q
    have same : principal (-p) y q z = principal p y q z :=
      ((native_sampled_conjugate_rows j W φ wave e mask p).2.2 y q z).2
    rw [same]
    exact solves z hz y q

#print axioms native_sampled_conjugate_rows
#print axioms native_sampled_velocity_conjugate
#print axioms native_sampled_conjugate_jets
#print axioms native_sampled_selected_owner

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
