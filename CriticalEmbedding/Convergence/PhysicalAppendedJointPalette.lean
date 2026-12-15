import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps
import CriticalEmbedding.Convergence.PhysicalAppendedSameRoom
import CriticalEmbedding.Convergence.PhysicalAppendedRoomCount

/-! One real palette shared by all incident cells, for both U × W and
the fourth response. The grid is not presumed uniform across charts.
Old-side movement and the high-rank angular count are distinct expenses. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister MeasureTheory
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

/-- The positional fields of the primary cover are unchanged. Raising
the tariff buys an upper bound for the two alphabets together. -/
def joint_room_cover {base : Site} {U : Weight} (old : MixedPrimaryCover base U)
    (cuts pre fresh payPre payFresh : ℝ≥0) : MixedPrimaryCover base U where
  source := old.source
  body := old.body
  primary := old.primary
  closed := old.closed
  realBody := old.realBody
  imagBody := old.imagBody
  label := old.label
  countRate := max old.countRate (cuts*(pre+fresh))
  loss := max old.loss (max payPre payFresh)
  count := by
    intro b z hz
    refine (old.count b z hz).trans ?_
    refine mul_le_mul ?_ ?_ (Real.rpow_nonneg base.positive.le _) (Subtype.property _)
    · exact NNReal.coe_le_coe.mpr (le_max_left _ _)
    · exact Real.rpow_le_rpow_of_exponent_ge base.positive base.small
        (neg_le_neg (NNReal.coe_le_coe.mpr (le_max_left _ _)))

/-- Charge the true union over all closed supports at x. The atlas
factor here is the actual overlap rather than the total count of cells. -/
theorem joint_room_palette (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut] {U V Z : Weight} {i : Fin 3}
    (A : Weight)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (old : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (room : Cut → Set M) (cuts pre fresh payPre payFresh : ℝ≥0)
    (palette : ∀ t, G.palette t ⊆ U.occupiedLetters (room t) ∪ (secondary A).occupiedLetters (room t))
    (cover : ∀ x, ((G.partition.fintsupport x).card:ℝ) ≤ cuts)
    (prior : ∀ t, ((U.occupiedModes (room t)).card:ℝ) ≤ (pre:ℝ)*site.amplitude^(-(payPre:ℝ)))
    (extra : ∀ t, ((A.occupiedModes (room t)).card:ℝ) ≤ (fresh:ℝ)*site.amplitude^(-(payFresh:ℝ))) :
    RegisteredGridSpectrum.roomPaletteBound site phase wave G
      (joint_room_cover old cuts pre fresh payPre payFresh) := by
  classical
  let loss := max old.loss (max payPre payFresh)
  let z := site.amplitude^(-(loss:ℝ))
  have zp : 0 ≤ z := Real.rpow_nonneg site.positive.le _
  have charge : (secondary A).hasLetterOrder 1 := by
    intro a
    let k : Key := .inr a.val
    exact ⟨{k},integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
      (Or.inr ⟨k,Finset.mem_singleton_self k,Or.inl rfl⟩))⟩
  let P := fun t => U.occupiedLetters (room t) ∪ (secondary A).occupiedLetters (room t)
  have single (t : Cut) : ((P t).card:ℝ) ≤ ((pre:ℝ)+fresh)*z := by
    have left := U.occupiedLetters_bound old.hasLetterOrder (room t)
    have right := (secondary A).occupiedLetters_bound charge (room t)
    rw [Nat.mul_one] at left right
    have card : (P t).card ≤ (U.occupiedModes (room t)).card + (A.occupiedModes (room t)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add left right)
    refine (Nat.cast_le.mpr card).trans ?_
    rw [Nat.cast_add,add_mul]
    refine add_le_add ((prior t).trans ?_) ((extra t).trans ?_)
    · have le : payPre ≤ loss := (le_max_left _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (neg_le_neg (NNReal.coe_le_coe.mpr le))) pre.property
    · have le : payFresh ≤ loss := (le_max_right _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (neg_le_neg (NNReal.coe_le_coe.mpr le))) fresh.property
  intro x
  let cells := G.partition.fintsupport x
  refine ⟨cells.biUnion P,?_,?_⟩
  · have sum : (cells.biUnion P).card ≤ ∑ t ∈ cells, (P t).card := Finset.card_biUnion_le
    calc
      _ ≤ ((∑ t ∈ cells, (P t).card : ℕ):ℝ) := Nat.cast_le.mpr sum
      _ = ∑ t ∈ cells, ((P t).card:ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _ ∈ cells, (((pre:ℝ)+fresh)*z) := Finset.sum_le_sum fun t _ => single t
      _ = (cells.card:ℝ)*(((pre:ℝ)+fresh)*z) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (cuts:ℝ)*(((pre:ℝ)+fresh)*z) :=
        mul_le_mul_of_nonneg_right (cover x) (mul_nonneg (add_nonneg pre.property fresh.property) zp)
      _ = ((cuts*(pre+fresh):ℝ≥0):ℝ)*z := by rw [NNReal.coe_mul,NNReal.coe_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) zp
  · intro t ht l hl
    exact Finset.mem_biUnion.mpr ⟨t,(G.partition.mem_fintsupport_iff _ _).mpr ht,palette t hl⟩
#print axioms joint_room_cover
#print axioms joint_room_palette

/-- The arc at a different chart need not be measured in the coordinates
of the observer. Select one point for each nonempty overlap, then apply
a fixed finite ball net in the *owner's* coordinates. -/
theorem joint_mask_cap (size : ℝ) :
    ∃ tiles : ℕ, ∀ {I₁ : Type*} [Fintype I₁] (charts : L → OpenPartialHomeomorph M X)
      (owner : I₁ → L) (mask : I₁ → M → ℝ) (center : I₁ → X) (w : Pos) (cap : ℕ)
      (B : Set M),
      (∀ i, tsupport (mask i) ⊆
        tsupport (materialPhysicalBump (charts (owner i)) (center i) w)) →
      (∀ i, Metric.closedBall (center i) (4*(w:ℝ)) ⊆ (charts (owner i)).target) →
      (∀ x : M, (Finset.univ.filter (fun i : I₁ => x ∈ tsupport
        (materialPhysicalBump (charts (owner i)) (center i) w))).card ≤ cap) →
      (∀ i j, owner i = owner j →
        ∀ x ∈ B, x ∈ tsupport (mask i) → ∀ y ∈ B, y ∈ tsupport (mask j) →
          dist (charts (owner i) x) (charts (owner j) y) ≤ size*(w:ℝ)) →
      (Finset.univ.filter (fun i : I₁ => ∃ x ∈ B, x ∈ tsupport (mask i))).card ≤
        Fintype.card L * tiles * cap := by
  classical
  obtain ⟨net,cover⟩ := (isCompact_closedBall (0:X) (4+size)).elim_finite_subcover
    (fun x : X => Metric.ball x 1) (fun _ => Metric.isOpen_ball)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨net.card,?_⟩
  intro I₁ fin charts owner mask center w cap B masks inside overlap small
  have origin (o : L) : ∃ z : X, ∀ i, owner i = o →
      ∀ x ∈ B, x ∈ tsupport (mask i) → dist (charts (owner i) x) z ≤ size*(w:ℝ) := by
    by_cases member : ∃ j, owner j = o ∧ ∃ y ∈ B, y ∈ tsupport (mask j)
    · obtain ⟨j,hj,y,hy,hmy⟩ := member
      exact ⟨charts (owner j) y,fun i hi x hx hmx =>
        small i j (hi.trans hj.symm) x hx hmx y hy hmy⟩
    · exact ⟨0,fun i hi x hx hmx => (member ⟨i,hi,x,hx,hmx⟩).elim⟩
  choose anchor radiusBound using origin
  let point := fun a : L × ↥net => (charts a.1).symm (anchor a.1 + (w:ℝ) • a.2.val)
  let indices := fun a => Finset.univ.filter (fun i : I₁ => point a ∈ tsupport (materialPhysicalBump (charts (owner i)) (center i) w))
  have bound : (Finset.univ.biUnion indices).card ≤ Fintype.card L * net.card * cap := by
    have h : (Finset.univ.biUnion indices).card ≤ (Finset.univ : Finset (L × ↥net)).card * cap := by
      apply Finset.card_biUnion_le_card_mul
      intro a _
      exact overlap (point a)
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_coe] using h
  refine (Finset.card_le_card ?_).trans bound
  intro i hi
  obtain ⟨x,hx,hm⟩ := (Finset.mem_filter.mp hi).2
  have hm' := masks i hm
  have dist₀ := (materialPhysicalBump_support_read _ (center i) w (inside i) hm').2
  let z := anchor (owner i)
  have wp := w.property
  have close : dist (center i) z ≤ (4+size)*(w:ℝ) := by
    refine (dist_triangle _ (charts (owner i) x) _).trans ?_
    rw [dist_comm (center i),add_mul]
    exact add_le_add dist₀ (radiusBound (owner i) i rfl x hx hm)
  let u := (w:ℝ)⁻¹ • (center i-z)
  have within₁ : u ∈ Metric.closedBall (0:X) (4+size) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos wp,←dist_eq_norm]
    exact (inv_mul_le_iff₀ wp).mpr (by rw [mul_comm]; exact close)
  obtain ⟨b,hb,adjacent⟩ := Set.mem_iUnion₂.mp (cover within₁)
  let y := z + (w:ℝ) • b
  have reach : dist y (center i) ≤ (w:ℝ) := by
    have back : (w:ℝ) • u = center i-z := by simp [u,smul_smul,wp.ne']
    have delta : y-center i = (w:ℝ) • (b-u) := by unfold y; rw [smul_sub,back]; abel
    rw [dist_eq_norm,delta,norm_smul,Real.norm_eq_abs,abs_of_pos wp,←dist_eq_norm,dist_comm b u]
    exact mul_le_of_le_one_right wp.le (Metric.mem_ball.mp adjacent).le
  let t : L × ↥net := ⟨owner i,⟨b,hb⟩⟩
  have target : y ∈ (charts (owner i)).target :=
    inside i (Metric.mem_closedBall.mpr (by linarith only [reach,wp]))
  have one : materialPhysicalBump (charts (owner i)) (center i) w (point t) = 1 := by
    apply materialPhysicalBump_one _ _ _ ((charts (owner i)).map_target target)
    change dist (charts (owner i) ((charts (owner i)).symm y)) (center i) ≤ 2*(w:ℝ)
    rw [(charts (owner i)).right_inv target]
    linarith only [reach,wp]
  refine Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  exact subset_tsupport _ (one.trans_ne one_ne_zero)
#print axioms joint_mask_cap


/-- Old chart centers have the larger sqrt n radius.  Use the actual
charged addresses of that cover and evaluate them on B. In a fine
replacement application B is already the larger pullback, not the
destination room. -/
theorem joint_old_bodies {site : Site} {W : Weight} (cover : MixedPrimaryCover site W)
    {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I₁ → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (address : Fin W.weight.count ≃ selectedSiteLayout atoms)
    (window : I₁ → Set X) (cw : ∀ i, IsCompact (window i))
    (step d : Pos) (r : ℕ) (sheets : I₁ → ℕ) (upper : ∀ i, sheets i ≤ r)
    (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))
    (rank : ℕ) (angular : ∀ i t, (atoms i t).count ≤ rank)
    (owner : I₁ → L) (mask : I₁ → M → ℝ)
    (β size : ℝ) (bn : 0 ≤ β) (sn : 0 ≤ size)
    (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^β)
    (B : Set M) (cap : ℕ)
    (many : (Finset.univ.filter (fun i : I₁ => ∃ x ∈ B, x ∈ tsupport (mask i))).card ≤ cap) :
    let h := site.amplitude
    let rad := (d:ℝ)*(2/(2*Real.sqrt (h^(2*β))))
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let tag := fun a => (address a).1.1
    let center := fun a => c (tag a) (address a).1.2
    (∀ a, cover.source a = owner (tag a)) →
    (∀ a, (site.chart (cover.source a)).symm '' cover.body a ⊆ tsupport (mask (tag a))) →
    (∀ a, cover.body a ⊆ (site.chart (cover.source a)).target) →
    (∀ a, cover.body a ⊆ Metric.closedBall (center a) (Real.sqrt (n:ℝ)*((d:ℝ)*(2/h^β)))) →
    (∀ i, ∀ x ∈ B, x ∈ tsupport (mask i) → ∀ y ∈ B, y ∈ tsupport (mask i) →
      dist (site.chart (owner i) x) (site.chart (owner i) y) ≤ size*rad) →
    ((W.occupiedModes B).card:ℝ) ≤
      ((cap:ℝ)*r*rank*(size+4*Real.sqrt (n:ℝ)+3)^n)*h^(-((n:ℝ)*(2*β))) := by
  classical
  intro h rad c tag center chart body target tight diameter
  let K := size+4*Real.sqrt (n:ℝ)
  let k := ⌊(2*rad+K*rad)/(step:ℝ)⌋₊
  let rooms := Finset.univ.filter (fun i : I₁ => ∃ x ∈ B, x ∈ tsupport (mask i))
  let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm
  let enc := address.trans node.symm
  let marked := (W.occupiedModes B).image enc
  have hp : 0 < h := site.positive
  have dp := d.property
  have radp : 0 < rad := by unfold rad; positivity
  have kp : 0 ≤ K := by dsimp only [K]; positivity
  have squeeze : d.val * (2 / h^β) = 2*rad := by
    have root : Real.sqrt (h^(2*β)) = h^β := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
      congr 1
      ring
    unfold rad
    rw [root]
    have hx := Real.rpow_pos_of_pos hp β
    field_simp
  have localized (a : Fin W.weight.count) (ha : a ∈ W.occupiedModes B) :
      ∃ p ∈ B, p ∈ tsupport (mask (tag a)) ∧
        dist (site.chart (owner (tag a)) p) (center a) ≤ Real.sqrt (n:ℝ)*(2*rad) := by
    obtain ⟨_,p,hp₀,hit⟩ := Finset.mem_filter.mp ha
    have inside : p ∈ (site.chart (cover.source a)).symm '' cover.body a :=
      hit.elim (fun h₁ => cover.realBody a h₁) (fun h₁ => cover.imagBody a h₁)
    refine ⟨p,hp₀,body a inside,?_⟩
    obtain ⟨y,hy,rfl⟩ := inside
    rw [←chart a,(site.chart (cover.source a)).right_inv (target a hy),←squeeze]
    exact Metric.mem_closedBall.mp (tight a hy)
  have selected : marked.card ≤ rooms.card*(r*((k+1)^n*rank)) := by
    refine live_address_count atoms window cw step r sheets idx upper k rank angular rooms marked ?_ ?_
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨x,hx,mx,_⟩ := localized a ha
      change (node (node.symm (address a))).1.1 ∈ rooms
      rw [Equiv.apply_symm_apply]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,mx⟩
    · intro i hi j hj eq
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
      change (node (node.symm (address a))).1.1 =
        (node (node.symm (address b))).1.1 at eq
      change dist (c (node (node.symm (address a))).1.1 (node (node.symm (address a))).1.2)
          (c (node (node.symm (address b))).1.1 (node (node.symm (address b))).1.2) < _
      simp only [Equiv.apply_symm_apply] at eq
      change tag a = tag b at eq
      have along (l : Fin W.weight.count) :
          c (node (node.symm (address l))).1.1 (node (node.symm (address l))).1.2 = center l :=
        congrArg (fun p : selectedSiteLayout atoms => c p.1.1 p.1.2) (node.apply_symm_apply (address l))
      rw [along a,along b]
      obtain ⟨x,hx,mx,ca⟩ := localized a ha
      obtain ⟨y,hy,my,cb⟩ := localized b hb
      have mid : dist (site.chart (owner (tag a)) x) (site.chart (owner (tag b)) y) ≤ size*rad := by
        rw [eq]
        exact diameter _ x hx (eq ▸ mx) y hy my
      have outer := (div_lt_iff₀ step.property).mp
        (show (2*rad+K*rad)/(step:ℝ) < ((k+1:ℕ):ℝ) by
          simpa only [Nat.cast_add,Nat.cast_one,k] using
            Nat.lt_floor_add_one ((2*rad+K*rad)/(step:ℝ)))
      refine lt_of_le_of_lt ?_ outer
      refine (dist_triangle _ (site.chart (owner (tag a)) x) _).trans ?_
      rw [dist_comm (center a)]
      refine (add_le_add ca ((dist_triangle _ (site.chart (owner (tag b)) y) _).trans
        (add_le_add mid cb))).trans ?_
      dsimp only [K]
      linarith only [radp]
  have counted : (W.occupiedModes B).card ≤ cap*(r*((k+1)^n*rank)) :=
    (Finset.card_image_of_injective _ enc.injective).symm.le.trans
      (selected.trans (Nat.mul_le_mul_right _ many))
  have budget := selected_room_grid_price (n:=n) step r cap rank K (2*β) β kp
    (by linarith) bn h hp site.small d spacing (K*rad) (mul_nonneg kp radp.le) le_rfl
  rw [show β + 2*β/2 = 2*β by ring] at budget
  exact (Nat.cast_le.mpr counted).trans budget
#print axioms joint_old_bodies

/-- Transport the cost through the actual larger rooms of a simultaneous
replacement. In particular the slot multiplicity, and the price of the
pullback rather than of the final set, both remain visible. -/
theorem joint_old_replacement {C₀ : Type*} (U W : Weight) (B : Set M)
    (room wide : C₀ → Set M) (slots : ℕ)
    (pull : ∀ A : Set M, (U.occupiedModes A).card ≤
      (W.occupiedModes (returnSourceRegion room wide A)).card * slots)
    (h β cost : ℝ)
    (paid : ((W.occupiedModes (returnSourceRegion room wide B)).card:ℝ) ≤
      cost*h^(-((n:ℝ)*(2*β)))) :
    ((U.occupiedModes B).card:ℝ) ≤ (cost*slots)*h^(-((n:ℝ)*(2*β))) := by
  refine (Nat.cast_le.mpr (pull B)).trans ?_
  rw [Nat.cast_mul,mul_right_comm cost]
  exact mul_le_mul_of_nonneg_right paid (Nat.cast_nonneg _)
#print axioms joint_old_replacement

/-- Both actual calls, in dependency order. The latter is available for
the cubic C built using the former. All geometric parameters, atoms and
widths of W stay fixed across these calls. No hypothesis assigns W to the
spectrum of U². The source of the whole mixed cubic is U × W. -/
theorem joint_selected_palette {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (U : Weight) (old : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (room : Cut → Set M) (cuts pre payPre : ℝ≥0)
    (prior : ∀ t, ((U.occupiedModes (room t)).card:ℝ) ≤ (pre:ℝ)*site.amplitude^(-(payPre:ℝ)))
    {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I₁ → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (pack : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial site)
    (window : I₁ → Set X) (cw : ∀ i, IsCompact (window i))
    (step : Pos) (r : ℕ)
    (sheets : I₁ → ℕ) (upper : ∀ i, sheets i ≤ r)
    (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))
    (rank : ℕ) (angular : ∀ i t, (atoms i t).count ≤ rank)
    (e : I₁ → OpenPartialHomeomorph M X) (mask : I₁ → M → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (e i).source)
    (names : ∀ i t θ, (pack i t θ).chart = e i)
    (cap : ℕ) (overlap : ∀ b, (Finset.univ.filter
      (fun i : I₁ => ∃ x ∈ room b, x ∈ tsupport (mask i))).card ≤ cap)
    (size β κ : ℝ≥0) (d : Pos) (gap : (step:ℝ) = (d:ℝ)*site.amplitude^(κ:ℝ))
    (jac : ∀ i, Fin (count i) → ℝ) (bill : ∀ i, Fin (count i) → angle i → ℝ) :
    let live := site.withMaterialPhases phase wave
    let rad := (d:ℝ)*(2/(2*Real.sqrt (site.amplitude^(β:ℝ))))
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let α := fun i t => freshRadialCenter (materialChartPart (e i) (mask i)) (c i t) rad
    let A := selectedSiteRegister atoms pack jac α bill d
    let W := secondary A
    let fresh : ℝ≥0 := (cap:ℝ≥0)*r*rank*(size+3)^n
    let payFresh : ℝ≥0 := (n:ℝ≥0)*(κ+β/2)
    let cover := joint_room_cover old cuts pre fresh payPre payFresh
    (∀ i t θ, (pack i t θ).body ⊆ Metric.closedBall (c i t) rad) →
    (∀ b i, ∀ x ∈ room b, x ∈ tsupport (mask i) →
      ∀ y ∈ room b, y ∈ tsupport (mask i) → dist (e i x) (e i y) ≤ size*rad) →
    (∀ G : RegisteredGridSpectrum live U W U 1 Cut,
      (∀ b, G.palette b ⊆ occupiedFeedbackPalette U W U 1 (room b)) →
      (∀ x, ((G.partition.fintsupport x).card:ℝ) ≤ cuts) →
      RegisteredGridSpectrum.roomPaletteBound site phase wave G cover) ∧
    (∀ V Z C : Weight, V.hasLetterOrder 2 →
      live.uses V (live.forcing U U U 0) → live.uses Z (live.forcing U V U 1) →
      live.uses C (live.forcing U W U 1) →
      ∀ H : RegisteredGridSpectrum live U (V.appendModes W) (Z.appendModes C) 2 Cut,
      (∀ b, H.palette b ⊆ occupiedFeedbackPalette U (V.appendModes W) (Z.appendModes C) 2 (room b)) →
      (∀ x, ((H.partition.fintsupport x).card:ℝ) ≤ cuts) →
      RegisteredGridSpectrum.roomPaletteBound site phase wave H cover) := by
  intro live rad c α A W fresh payFresh cover safe small
  have extra (b : Cut) :
      ((A.occupiedModes (room b)).card:ℝ) ≤ (fresh:ℝ)*site.amplitude^(-(payFresh:ℝ)) := by
    let diam := (size:ℝ)*rad
    have pos : 0 ≤ diam := mul_nonneg size.property (mul_nonneg d.property.le
      (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))
    obtain ⟨cnt,contained⟩ := selected_room_bodies atoms window cw step r sheets idx pack upper rank angular
      e mask inside rad diam (room b) (small b) names safe
    have bound := (Finset.card_le_card (contained jac bill d)).trans
      (cnt.trans (Nat.mul_le_mul_right _ (overlap b)))
    have rate := selected_room_grid_price (n := n) step r cap rank (size:ℝ) (β:ℝ) (κ:ℝ)
      size.property β.property κ.property site.amplitude site.positive site.small d gap diam pos le_rfl
    refine (Nat.cast_le.mpr bound).trans ?_
    simpa only [fresh,payFresh,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_add,NNReal.coe_div,
      NNReal.coe_natCast,NNReal.coe_ofNat] using rate
  constructor
  · intro G sub many
    refine joint_room_palette site phase wave A G old room cuts pre fresh payPre payFresh
      ?_ many prior extra
    intro b
    have s := sub b
    simpa only [occupiedFeedbackPalette,if_pos (by decide : 1 ≤ (1:Fin 3).val),
      if_neg (by decide : ¬ 2 ≤ (1:Fin 3).val),Finset.union_empty] using s
  · intro V Z C order v z mixed H sub many
    refine joint_room_palette site phase wave A H old room cuts pre fresh payPre payFresh
      ?_ many prior extra
    intro b
    have h : H.palette b ⊆ occupiedFeedbackPalette U (V.appendModes (secondary A))
        (Z.appendModes C) 2 (room b) := sub b
    rw [local_appended_palette live U V Z A C old.hasLetterOrder order v z mixed (room b)] at h
    exact h
#print axioms joint_selected_palette

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
