import CriticalEmbedding.Feedback.ActiveTaylorGridReturn
import CriticalEmbedding.Feedback.PhysicalSiteExponentTransport

/-!
# The same signed cell at every admissible purchase exponent

A failed packet determines an original tangent and its image in one
maximal cell of each grid. Keep both choices when the observer width
changes. Pull each proposed primary cover back to the run site, use
its entire selected history there, then identify the returned spectrum
with the one built from the proposed cover. No estimate depending on
the old observer width is used at the new width.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Feedback.PhysicalBand

universe u w
variable {n r : ℕ} {idx : Type w} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- The actual spectrum obtained after pulling back a new cover and
changing the old observer exponent is the spectrum of that same cover.
Its labels, entries and the full row-zero alternative stay fixed. -/
theorem history_second_return_withExponent [DecidableEq idx] [CompactSpace M]
    (site : MixedPhysicalSite Reg idx n M)
    (origin : idx → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ j p, p ∈ tsupport (site.atlas.part j) →
      gridCardinalStencil (nativeChart (site.chart j) (origin j) mesh p) ⊆ box)
    (exponent : ℝ) (nonneg : 0 ≤ exponent) (small : exponent ≤ 1/100)
    (U : MixedPhysicalWeight Reg n M)
    (cover : MixedPrimaryCover (site.withExponent exponent nonneg small) U)
    (c : (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ)))) (y u : X) (B : ℝ) :
    let back := cover.on_same_observations site rfl rfl rfl
    let G := historyMixedSpectrum site origin mesh box enough U U U 0 back (by simp) (by simp)
    let H := historyMixedSpectrum (site.withExponent exponent nonneg small)
      origin mesh box enough U U U 0 cover (by simp) (by simp)
    H = G.withExponent exponent nonneg small ∧
      (GridSecondReturnAt H c y u B ↔ GridSecondReturnAt G c y u B) := by
  intro back G H
  have same : G.withExponent exponent nonneg small = H :=
    historyMixedSpectrum_withExponent site origin mesh box enough U U U 0 back
      (by simp) (by simp) exponent nonneg small
  refine ⟨same.symm,?_⟩
  rw [← same] <;> exact Iff.rfl

/-- The cell, the Jacobian image, the sign and the two-slot identity
precede every purchase. Only the observer exponent, primary field and
its actual cover are supplied after this choice. -/
def ActiveTaylorExponentReturn (r : ℕ) (site : MixedPhysicalSite Reg idx n M)
    (g : Reference.Draft.Metric n M) (Fn : M → CriticalEmbedding.E (criticalDim n))
    (i : idx) (z v : X) (B : ℝ) : Prop :=
  let d := site.chart i
  let x := d.symm z
  let N := (Fintype.card idx * 2^n : ℕ)
  let under := B / (site.atlas.activeTaylorPrice^2 * (N:ℝ))
  ∀ [DecidableEq idx] (origin : idx → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ j p, p ∈ tsupport (site.atlas.part j) →
      gridCardinalStencil (nativeChart (site.chart j) (origin j) mesh p) ⊆ box),
    let P := physicalGridPartition site.atlas site.center site.scale origin mesh box enough
    ∃ c : (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ))),
      let j := c.val.1
      let e := site.chart j
      let y := e x
      let w := P c x
      let u := fderiv ℝ ((e : M → X) ∘ (d.symm : X → M)) z v
      0 < w ∧ (∀ t, P t x ≤ w) ∧ 1 ≤ (N:ℝ)*w ∧ e.symm y = x ∧
      y ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh j c.val.2 ∧
      Metric.ball y site.atlas.radius ⊆ site.obs j ∧
      u ≠ 0 ∧ ‖u‖ ≤ site.atlas.activeTaylorPrice * ‖v‖ ∧
      SamePointTaylorSign g Fn site.σ site.amplitude site.demand e y u
        (B/site.atlas.activeTaylorPrice^2 * ‖u‖^2) ∧
      under * ‖u‖^2 < |w * quarticPacketComponent e u u site.demand.val y| ∧
      (∀ S : TensorSection (I := IM) (M := M),
        chartTensorField d S z v v = chartTensorField e S y u u) ∧
      ∀ (other : ℝ) (bn : 0 ≤ other) (fine : 2*other ≤ blockExponent r/4096)
        [CompactSpace M] (U : MixedPhysicalWeight Reg n M)
        (cover : MixedPrimaryCover (site.withBlockExponent r other bn fine) U),
        let G := historyMixedSpectrum (site.withBlockExponent r other bn fine)
          origin mesh box enough U U U 0 cover (by simp) (by simp)
        (under * ‖u‖^2)/2 < |w *
          quarticPacketComponent e u u (quarticSecondForcing site.demand U.weight) y| ∨
          GridSecondReturnAt G c y u (under * ‖u‖^2)

/-- Preserve the previously chosen cell even if the purchase parameter
is supplied after that cell. The forcing branch reads the same tensor,
and the return branch is transported on the actual new history. -/
theorem ActiveTaylorGridReturn.all_block_exponents
    {site : MixedPhysicalSite Reg idx n M}
    {g : Reference.Draft.Metric n M} {Fn : M → CriticalEmbedding.E (criticalDim n)}
    {i : idx} {z v : X} {B : ℝ}
    (paid : ActiveTaylorGridReturn site g Fn i z v B) (r : ℕ) :
    ActiveTaylorExponentReturn r site g Fn i z v B := by
  unfold ActiveTaylorExponentReturn
  intro d x N under dec origin mesh box enough P
  obtain ⟨c,pos,mx,count,point,body,ball,nz,bound,sign,loud,slots,returns⟩ :=
    @paid dec origin mesh box enough
  refine ⟨c,?_⟩
  intro j e y w u
  refine ⟨pos,mx,count,point,body,ball,nz,bound,sign,loud,slots,?_⟩
  intro other bn fine compact U cover G
  let back := cover.on_same_observations site rfl rfl rfl
  rcases @returns compact U back with rest | ret
  · exact Or.inl rest
  have low : 0 ≤ blockExponent r+2*other := by linarith only [blockExponent_pos r,bn]
  have high : blockExponent r+2*other ≤ 1/100 := by linarith only [blockExponent_le r,fine]
  exact Or.inr ((history_second_return_withExponent site origin mesh box enough
    (blockExponent r+2*other) low high U cover c y u (under * ‖u‖^2)).2.mpr ret)

variable {ag : BufferedScalarAtlas idx n M}
  {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}

/-- Only the attained run parameter occurs in the failure. The same
smoothed pair, original installed map and selected direction serve every
admissible purchase on these phases and wavelengths. -/
theorem PhysicalIterationStandard.active_exponent_return_of_packet_failure
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    (observe : ∀ i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block r)
        (blocks.block (r+1)).grade (ag.nativeCharts c s i) z)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (slot : (ε:ℝ) ≤ (fee r 1:ℝ))
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    let σ := (s:ℝ)*μ
    let Fn := installedPosition Fstar p.position σ
    let B := (demandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let block := blocks.block r
    let pair := smoothedCorrectionPair block.grade (p.width*p.amplitude^block.ε)
      atlas.part atlas.chart atlas.cutoff p.position (originalTransferDemand g Fn σ p.amplitude)
    site.reference = installedPosition Fstar pair.1 σ ∧ site.demand = pair.2 ∧
    ∃ i z v, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧ v ≠ 0 ∧
      SamePointTaylorSign g Fn σ p.amplitude site.demand (site.chart i) z v (B*‖v‖^2) ∧
      ActiveTaylorExponentReturn r site g Fn i z v B ∧
      ∀ (other : ℝ) (bn : 0 ≤ other) (otherFine : 2*other ≤ blockExponent r/4096),
        site.withBlockExponent r other bn otherFine =
          physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
            r other bn otherFine p windows.phase windows.wavelength := by
  intro site σ Fn B atlas block pair
  obtain ⟨ref,demand,i,z,v,inside,live,sign,paid⟩ :=
    PhysicalIterationStandard.active_signed_grid_of_packet_failure
      (budget:=budget) (hg:=hg) K fee prices observe smooth hμ hμ₁ std entry β positive fine
      windows ε small slot missing
  refine ⟨ref,demand,i,z,v,inside,live,sign,paid.all_block_exponents r,?_⟩
  intro other bn otherFine
  exact physicalMixedSite_withBlockExponent ag windows.geometry c s hs (blocks.block r)
    g Fstar smooth μ hμ hμ₁ r β other positive fine bn otherFine p windows.phase windows.wavelength

#print axioms history_second_return_withExponent
#print axioms ActiveTaylorExponentReturn
#print axioms ActiveTaylorGridReturn.all_block_exponents
#print axioms PhysicalIterationStandard.active_exponent_return_of_packet_failure

end CriticalEmbedding.Convergence
end
