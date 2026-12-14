import CriticalEmbedding.Feedback.ActiveTaylorSign
import CriticalEmbedding.Feedback.GridSecondReturnValue

/-!
# Read the signed direction on one physical cell

The Taylor direction precedes the grid. For every admissible grid,
choose a maximal cell at the same physical point. The actual chart
transition takes the given vector into this cell before the primary
field and cover are supplied. The original map remains in the signed
metric comparison while the packet site uses its smoothed reference.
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

private theorem weighted_signed_value {B T N w q a : ℝ} (pos : 0 < w) (paid : 1 ≤ N*w)
    (heavy : B/T^2 * a < |q|) : B/(T^2*N) * a < |w*q| := by
  have count : 0 < N := pos_of_mul_pos_left (zero_lt_one.trans_le paid) pos.le
  rw [← div_div,div_mul_eq_mul_div,div_lt_iff₀ count,abs_mul,abs_of_pos pos]
  calc
    _ < |q| := heavy
    _ ≤ |q| * (N*w) := le_mul_of_one_le_right (abs_nonneg _) paid
    _ = _ := by ring

/-- The signed reading keeps its own two-slot price. Only the weighted
return pays the further overlap price. Compactness is needed when the
actual history spectrum is formed. -/
def ActiveTaylorGridReturn (site : MixedPhysicalSite Reg idx n M)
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
      ∀ [CompactSpace M] (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U),
        let G := historyMixedSpectrum site origin mesh box enough U U U 0 cover (by simp) (by simp)
        (under * ‖u‖^2)/2 < |w *
          quarticPacketComponent e u u (quarticSecondForcing site.demand U.weight) y| ∨
          GridSecondReturnAt G c y u (under * ‖u‖^2)

/-- The owner reads the Jacobian image of the original vector, for all
primary draws with their own actual covers. -/
theorem active_grid_return_of_sign (site : MixedPhysicalSite Reg idx n M)
    (g : Reference.Draft.Metric n M) (Fn : M → CriticalEmbedding.E (criticalDim n))
    (i : idx) (z v : X) {B : ℝ}
    (inside : z ∈ atlasTaylorWindow site.atlas.part site.chart i site.atlas.radius)
    (sign : SamePointTaylorSign g Fn site.σ site.amplitude site.demand (site.chart i)
      z v (B*‖v‖^2)) :
    ActiveTaylorGridReturn site g Fn i z v B := by
  unfold ActiveTaylorGridReturn
  intro d x N under dec origin mesh box enough P
  obtain ⟨c,pos,mx,paid,active,room,_,body,ball,_,_⟩ :=
    exists_grid_taylor_value site.atlas site.center site.scale origin mesh box enough
      site.smallScale i z inside
  refine ⟨c,?_⟩
  intro j e y w u
  obtain ⟨point,live,bound,signed⟩ :=
    site.atlas.active_taylor_sign site.center site.scale site.smallScale i z v inside
      j active site.demand site.positive.le sign
  have loud : under * ‖u‖^2 < |w * quarticPacketComponent e u u site.demand.val y| :=
    weighted_signed_value (B := B) (T := site.atlas.activeTaylorPrice) (N := (N:ℝ))
      (a := ‖u‖^2) (q := quarticPacketComponent e u u site.demand.val y) pos paid signed.heavy
  -- A bound already paid at the original point, for instance on an
  -- actual normal mean, can now be read verbatim in the owner's chart.
  have slots := (site.atlas.active_taylor_slots site.center site.scale site.smallScale
    i z inside j active v).2.2
  refine ⟨pos,mx,paid,point,body,ball,live,bound,signed,loud,slots,?_⟩
  intro compact U cover G
  have positive : 0 < B := pos_of_mul_pos_left sign.1 (sq_nonneg _)
  have rate : 0 ≤ under := div_nonneg positive.le (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have read : G.partition c (e.symm y) = w := congrArg (fun p ↦ P c p) point
  have big : under * ‖u‖^2 < |G.partition c (e.symm y) *
      quarticPacketComponent e u u site.demand.val y| := by
    rw [read]
    exact loud
  rcases G.second_return_of_direction c y u body (e.map_source room.1)
      (mul_nonneg rate (sq_nonneg ‖u‖)) (pos.trans_eq read.symm) big with rest | ret
  · apply Or.inl
    rw [← read]
    exact rest
  exact Or.inr ret

variable {ag : BufferedScalarAtlas idx n M}
  {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}

/-- The original input position is used for the signed defect. The
site reference is obtained from the first component of the very same
smoothed pair whose second component supplies the demand. -/
theorem PhysicalIterationStandard.active_signed_grid_of_packet_failure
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
      ActiveTaylorGridReturn site g Fn i z v B := by
  intro site σ Fn B atlas block pair
  obtain ⟨i,z,v,inside,live,sign⟩ :=
    PhysicalIterationStandard.same_point_sign_of_packet_failure
      (budget:=budget) (hg:=hg) K fee prices observe smooth hμ hμ₁ std entry β positive fine
      windows ε small slot missing
  exact ⟨rfl,rfl,i,z,v,inside,live,sign,active_grid_return_of_sign site g Fn i z v (B := B) inside sign⟩

#print axioms ActiveTaylorGridReturn
#print axioms active_grid_return_of_sign
#print axioms PhysicalIterationStandard.active_signed_grid_of_packet_failure

end CriticalEmbedding.Convergence
end
