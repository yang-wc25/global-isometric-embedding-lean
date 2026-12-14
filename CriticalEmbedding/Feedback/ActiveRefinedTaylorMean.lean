import CriticalEmbedding.Feedback.RefinedTaylorMean
import CriticalEmbedding.Feedback.ActiveTaylorGridReturn

/-!
# A negative normal reading at the active grid point

The amplitude gate depends only on the atlas, stage and allowance.
After refinement the same family can be tested against every signed
Taylor direction. Remove the discounted last tensor in the original
chart, then move both slots of each surviving strain into one maximal
cell. The absolute thresholds for these strains remain unchanged.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal BigOperators

namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

universe u w
variable {n m depth : ℕ} {idx : Type w} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Weight" => MixedPhysicalWeight Key n M

/-- A single original layer and slot, before any choice of a grid. -/
def NegativeTaylorLayer (site : Site) (family : Fin depth → PhysicalBand n M)
    (s : Fin depth → ℝ) (k : Fin depth) (l : Fin (family k).normals)
    (L : ℝ) (e : OpenPartialHomeomorph M X) (z v : X) : Prop :=
  let mean := finiteNormalMean Finset.univ (means family s)
  e.symm z ∈ tsupport ((family k).field l).field ∧
    quarticPacketComponent e v v (linearStrain (I:=IM) site.slope site.G mean.field) z < -(L/2) ∧
    (family k).strain site.G site.slope e z v v < -(L/4) ∧
    quarticPacketComponent e v v
      (linearStrain (I:=IM) site.slope site.G ((family k).field l).field) z < 0

theorem NegativeTaylorLayer.transport {site : Site} {family : Fin depth → PhysicalBand n M}
    {s : Fin depth → ℝ} {k : Fin depth} {l : Fin (family k).normals}
    {L : ℝ} {d e : OpenPartialHomeomorph M X} {z v y u : X}
    (negative : NegativeTaylorLayer site family s k l L d z v)
    (point : e.symm y = d.symm z)
    (slots : ∀ S : TensorSection (I:=IM) (M:=M),
      chartTensorField d S z v v = chartTensorField e S y u u) :
    NegativeTaylorLayer site family s k l L e y u := by
  have carry (P : QuarticMeanField n M) :
      quarticPacketComponent d v v (linearStrain (I:=IM) site.slope site.G P.field) z =
        quarticPacketComponent e u u (linearStrain (I:=IM) site.slope site.G P.field) y :=
    slots (linearStrain (I:=IM) site.slope site.G P.field)
  obtain ⟨hit,mean,layer,slot⟩ := negative
  exact ⟨point.symm ▸ hit,
    (carry (finiteNormalMean Finset.univ (means family s))).symm.trans_lt mean,
    (carry (finiteNormalMean Finset.univ (family k).field)).symm.trans_lt layer,
    (carry ((family k).field l)).symm.trans_lt slot⟩

variable [Fintype idx] [T2Space M]

private theorem negative_second_read (T : Tensor) (e : OpenPartialHomeomorph M X) (y u : X)
    {L w t : ℝ} (live : 0 < L) (pos : 0 < w)
    (down : quarticPacketComponent e u u T.val y < -L)
    (loud : t < |w * quarticPacketComponent e u u T.val y|) (A : QuarticWeight n M) :
    quarticPacketComponent e u u (quarticSecondForcing T A) y < -L ∧
      t < |w * quarticPacketComponent e u u (quarticSecondForcing T A) y| := by
  let x := e.symm y
  let a := inverseChartTangent e y u
  let initial := quarticPacketComponent e u u T.val y
  let response := quarticPacketComponent e u u (quarticSecondForcing T A) y
  have reduced : response ≤ initial := by
    have eq : response = initial - ‖mvfderiv IM A.field x a‖^2 :=
      congrArg (fun b : ℝ ↦ initial - b) (real_inner_self_eq_norm_sq (mvfderiv IM A.field x a))
    exact eq.trans_le (sub_le_self _ (sq_nonneg _))
  have below : w * initial < 0 :=
    mul_neg_of_pos_of_neg pos (down.trans (neg_lt_zero.mpr live))
  have same : w * response ≤ w * initial := mul_le_mul_of_nonneg_left reduced pos.le
  refine ⟨reduced.trans_lt down,loud.trans_le ?_⟩
  change |w * initial| ≤ |w * response|
  rw [abs_of_neg below,abs_of_neg (same.trans_lt below)]
  exact neg_le_neg same

/-- The active owner reads the entire normal mean and the same individual
layer and slot. For any primary field, the actual second forcing is
strictly negative at the original threshold, including after weighting
at the lower grid threshold. -/
def ActiveNegativeTaylorLayer (site : Site) (family : Fin depth → PhysicalBand n M)
    (s : Fin depth → ℝ) (k : Fin depth) (l : Fin (family k).normals)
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
      NegativeTaylorLayer site family s k l (B*‖v‖^2) e y u ∧
      (∀ A : QuarticWeight n M,
        quarticPacketComponent e u u (quarticSecondForcing site.demand A) y < -(B*‖v‖^2) ∧
        under * ‖u‖^2 < |w * quarticPacketComponent e u u (quarticSecondForcing site.demand A) y|) ∧
      ∀ [CompactSpace M] (U : MixedPhysicalWeight Key n M) (cover : MixedPrimaryCover site U),
        let G := historyMixedSpectrum site origin mesh box enough U U U 0 cover (by simp) (by simp)
        (under * ‖u‖^2)/2 < |w *
          quarticPacketComponent e u u (quarticSecondForcing site.demand U.weight) y| ∨
          GridSecondReturnAt G c y u (under * ‖u‖^2)

theorem active_negative_layer_of_return {site : Site} {family : Fin depth → PhysicalBand n M}
    {s : Fin depth → ℝ} {k : Fin depth} {l : Fin (family k).normals}
    {g : Reference.Draft.Metric n M} {Fn : M → CriticalEmbedding.E (criticalDim n)}
    {i : idx} {z v : X} {B : ℝ}
    (active : ActiveTaylorGridReturn site g Fn i z v B)
    (strict : 0 < B*‖v‖^2)
    (down : quarticPacketComponent (site.chart i) v v site.demand.val z < -(B*‖v‖^2))
    (negative : NegativeTaylorLayer site family s k l (B*‖v‖^2) (site.chart i) z v) :
    ActiveNegativeTaylorLayer site family s k l g Fn i z v B := by
  unfold ActiveNegativeTaylorLayer
  intro d x N under dec origin mesh box enough P
  obtain ⟨c,live,mx,paid,point,body,ball,nz,bound,signed,loud,slots,returns⟩ :=
    @active dec origin mesh box enough
  refine ⟨c,?_⟩
  intro j e y w u
  have current : quarticPacketComponent e u u site.demand.val y < -(B*‖v‖^2) :=
    (slots site.demand.val).symm.trans_lt down
  exact ⟨live,mx,paid,point,body,ball,nz,bound,signed,loud,slots,
    negative.transport (e:=e) (y:=y) (u:=u) point slots,
    negative_second_read site.demand e y u strict live current loud,returns⟩

variable [DecidableEq idx] [CompactSpace M]
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Choose the refinement once. For each prescribed signed direction,
the positive case retains the grid return. In the negative case the
actual terminal price excludes the discounted tail before the grid is
chosen. The owner, layer, and slot then work on every admissible grid. -/
theorem first_mean_with_active_return
    {q stage : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ε : Pos) (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (site : Site) (early : site.amplitude ≤ (longTaylorMeanEntry site.atlas stage ε:ℝ)) :
    let depth := (refinement_depth stage).choose
    ∀ (order : Fin (depth+1) → ℕ) (C : ℝ)
      (keep : Fin depth → Tensor → PhysicalBand n M → Prop),
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis site.atlas win stage m rates cost
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := fun i : Fin (depth+1) => (⟨bandWidth par depth h i.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    site.exponent = blockExponent stage + 2*par.β →
    (cost.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0 →
    1 ≤ (cost.meanError 0:ℝ) → r ≤ 1/2 → N ≤ order (Fin.last depth) →
    Priced site site.demand (order 0) v C →
    (∀ i : Fin depth, ∀ T : Tensor, Priced site T (order i.castSucc) (d i.castSucc)
        (if i.val = 0 then C else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
        Priced site (P.defect site T) (order i.succ) (d i.succ) r) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      (∀ j : Fin depth, Nonempty (LocalNormals S site (family j) (N+2) v
        (((cost.mean 0).coefficient:ℝ)/2))) ∧
      Priced site (T (Fin.last depth)) (order (Fin.last depth)) (d (Fin.last depth)) 1 ∧
      (∀ (g : Reference.Draft.Metric n M) (Fn : M → CriticalEmbedding.E (criticalDim n))
         (i : idx) (z u : X), z ∈ atlasTaylorWindow site.atlas.part site.chart i site.atlas.radius →
        let B := (demandValueAllowance site.atlas stage ε:ℝ)*h^(9/8:ℝ)
        let L := B*‖u‖^2
        let e := site.chart i
        SamePointTaylorSign g Fn site.σ h site.demand e z u L →
        (L < quarticPacketComponent e u u site.demand.val z ∧
          ActiveTaylorGridReturn site g Fn i z u B) ∨
        (quarticPacketComponent e u u site.demand.val z < -L ∧
          |r^depth * quarticPacketComponent e u u (T (Fin.last depth)).val z| ≤ L/2 ∧
          ∃ (k : Fin depth) (l : Fin (family k).normals)
            (book : LocalNormals S site (family k) (N+2) v (((cost.mean 0).coefficient:ℝ)/2)),
            e.symm z ∈ (site.chart (book.owner l)).symm '' (book.chart l).support ∧
            e.symm z ∈ site.window (book.owner l) ∧
            NegativeTaylorLayer site family s k l L e z u ∧
            ActiveNegativeTaylorLayer site family s k l g Fn i z u B)) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates cost U V Z (0:Fin 2).castSucc) := by
  intro depth order C keep win par N h r s v d width loss reserve margin small last initial step
  obtain ⟨positive,enough⟩ := (refinement_depth stage).choose_spec
  obtain ⟨T,family,first,kept,advance,books,endPrice,read,data⟩ :=
    first_mean_by_refinement_with_terminal (q:=q) (m:=m) (stage:=stage)
      stress dual basis site rates cost positive enough.le order C keep
      width loss reserve margin small last initial step
  refine ⟨T,family,first,kept,advance,books,endPrice,?_,data⟩
  intro g Fn i z u inside B L e sign
  have active := active_grid_return_of_sign site g Fn i z u (B:=B) inside sign
  rcases sign.2.2 with short | long
  · exact Or.inl ⟨short.1,active⟩
  have negative : quarticPacketComponent e u u site.demand.val z < -L := long.1
  have seen : z ∈ site.obs i := site.atlas.native_window_subset_cutoff
    site.center site.scale site.smallScale i (subset_closure inside)
  obtain ⟨bound,_,choice⟩ := read i z u seen L sign.1 negative
  have gain : r^depth ≤ B/2 :=
    (longTaylorMeanEntry_spec site.atlas stage ε site.positive early).2
  have tail : |r^depth * quarticPacketComponent e u u (T (Fin.last depth)).val z| ≤ L/2 :=
    bound.trans ((mul_le_mul_of_nonneg_right gain (sq_nonneg ‖u‖)).trans_eq
      (by dsimp only [L]; ring))
  obtain ⟨mean,k,layer,l,hit,slot,book,support,window⟩ :=
    choice.resolve_left (not_lt_of_ge (abs_le.mp tail).1)
  have old : NegativeTaylorLayer site family s k l L e z u := ⟨hit,mean,layer,slot⟩
  exact Or.inr ⟨negative,tail,k,l,book,support,window,old,
    active_negative_layer_of_return active sign.1 negative old⟩

#print axioms NegativeTaylorLayer
#print axioms NegativeTaylorLayer.transport
#print axioms ActiveNegativeTaylorLayer
#print axioms active_negative_layer_of_return
#print axioms first_mean_with_active_return

end CriticalEmbedding.Feedback.PhysicalBand
end
