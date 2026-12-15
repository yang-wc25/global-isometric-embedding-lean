import CriticalEmbedding.Convergence.PhysicalAppendedPrincipal
import CriticalEmbedding.Coefficients.NativeActiveMaterialPartition
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import Mathlib.Data.ZMod.Basic

/-! The cost of the actual selected angular addresses, per physical
room. The owner, copy and angle labels do not disappear in the grid count. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister MeasureTheory
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {s : ℝ // 0 < s}

/-- Reduction is injective on the stated diameter, not on the whole lattice. -/
theorem room_lattice_reduction (step : Pos) (k : ℕ) (u v : Ix)
    (close₀ : dist (physicalLatticeSite (step:ℝ) u) (physicalLatticeSite (step:ℝ) v) <
      ((k+1:ℕ):ℝ)*(step:ℝ))
    (equal : (fun j => (u j : ZMod (k+1))) = (fun j => (v j : ZMod (k+1)))) :
    u = v := by
  funext j
  have divs := (ZMod.intCast_eq_intCast_iff_dvd_sub (u j) (v j) (k+1)).mp (congrFun equal j)
  by_contra miss
  have nonzero : v j - u j ≠ 0 := sub_ne_zero.mpr (Ne.symm miss)
  have lower : k+1 ≤ (v j-u j).natAbs := by
    exact Int.natAbs_le_of_dvd_ne_zero divs nonzero
  have bound : ((k+1:ℕ):ℝ) ≤ |(v j:ℝ)-(u j:ℝ)| := by
    have cast : ((k+1:ℕ):ℝ) ≤ ((v j-u j).natAbs:ℝ) := by exact_mod_cast lower
    have out : ((v j-u j).natAbs:ℝ) = |((v j-u j:ℤ):ℝ)| := by
      simpa only [Int.cast_natCast,Int.cast_abs] using
        congrArg (fun t : ℤ => (t : ℝ)) (Int.natCast_natAbs (v j-u j))
    rw [out, Int.cast_sub] at cast
    exact cast
  have upper := (PiLp.norm_apply_le (physicalLatticeSite (step:ℝ) v -
    physicalLatticeSite (step:ℝ) u) j).trans_lt
    (show ‖physicalLatticeSite (step:ℝ) v - physicalLatticeSite (step:ℝ) u‖ <
      ((k+1:ℕ):ℝ)*(step:ℝ) from by rw [←dist_eq_norm,dist_comm]; exact close₀)
  change ‖-(step:ℝ)*(v j:ℝ) - (-(step:ℝ))*(u j:ℝ)‖ < _ at upper
  rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos step.property,mul_comm] at upper
  exact not_lt_of_ge (mul_le_mul_of_nonneg_right bound step.property.le) upper

variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (window : I → Set (CriticalEmbedding.E n)) (cw : ∀ i, IsCompact (window i))
    (step : Pos) (r : ℕ)
    (sheets : I → ℕ) (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))

/-- Retain even the singleton and the repeated angular atoms. Two
addresses with the same carrier still count twice. -/
theorem live_address_count (upper : ∀ i, sheets i ≤ r) (k rank : ℕ) (angular : ∀ i t, (atoms i t).count ≤ rank)
    (rooms : Finset I) (s : Finset (Fin (Fintype.card (selectedSiteLayout atoms)))) :
    let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    (∀ a ∈ s, (node a).1.1 ∈ rooms) →
    (∀ a ∈ s, ∀ b ∈ s, (node a).1.1 = (node b).1.1 →
      dist (c (node a).1.1 (node a).1.2) (c (node b).1.1 (node b).1.2) <
        ((k+1:ℕ):ℝ)*(step:ℝ)) →
    s.card ≤ rooms.card*(r*((k+1)^n*rank)) := by
  classical
  intro node c present close₀
  let address := fun h : selectedSiteLayout atoms =>
    (h.1.1,Fin.castLE (upper h.1.1) (idx h.1.1 h.1.2).1,
     (fun j => (((idx h.1.1 h.1.2).2.val j : ℤ) : ZMod (k+1))),h.2.2.val)
  have unique (a b : selectedSiteLayout atoms) (eq : address a = address b)
      (tight : dist (c a.1.1 a.1.2) (c b.1.1 b.1.2) < ((k+1:ℕ):ℝ)*(step:ℝ)) :
      a = b := by
    rcases a with ⟨⟨i,t⟩,a,u⟩
    rcases b with ⟨⟨l,p⟩,b,v⟩
    have own : i = l := congrArg Prod.fst eq
    subst l
    have copy : (idx i t).1 = (idx i p).1 := Fin.ext (congrArg (fun x => x.2.1.val) eq)
    have red : (fun j => (((idx i t).2.val j:ℤ) : ZMod (k+1))) =
        (fun j => (((idx i p).2.val j:ℤ) : ZMod (k+1))) := congrArg (fun x => x.2.2.1) eq
    have same : t = p := (idx i).injective (Prod.ext copy
      (Subtype.ext (room_lattice_reduction step k _ _ tight red)))
    subst p
    have tick : a = b := Subsingleton.elim _ _
    have angleEq : u = v := Fin.ext (congrArg (fun x => x.2.2.2) eq)
    subst b; subst v; rfl
  let box := rooms ×ˢ ((Finset.univ : Finset (Fin r)) ×ˢ
    ((Finset.univ : Finset (Fin n → ZMod (k+1))) ×ˢ Finset.range rank))
  have le : s.card ≤ box.card := by
    refine Finset.card_le_card_of_injOn (fun a => address (node a)) ?_ ?_
    · intro a ha
      exact Finset.mem_product.mpr ⟨present a ha,Finset.mem_product.mpr
        ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr ((node a).2.2.isLt.trans_le (angular _ _))⟩⟩⟩
    · intro a ha b hb h
      exact node.injective (unique _ _ h (close₀ a ha b hb (congrArg Prod.fst h)))
  simpa only [box,Finset.card_product,Finset.card_univ,Finset.card_range,
    Fintype.card_fun,Fintype.card_fin,ZMod.card] using le


#print axioms room_lattice_reduction
#print axioms live_address_count

variable {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
variable {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
variable (Z : ∀ i : I, Fin (count i) → angle i → FixedGaussianMaterial
  (show MixedPhysicalSite (ℕ ⊕ ℕ) L n M from base))

/-- The count covers whole *bodies* meeting B. In particular it is valid at
a boundary point where neither velocity is known to be nonzero. There is
no requirement that charts with different owners use the same coordinates. -/
theorem selected_room_bodies (upper : ∀ i, sheets i ≤ r) (rank : ℕ) (angular : ∀ i t, (atoms i t).count ≤ rank)
    (e : I → OpenPartialHomeomorph M X) (mask : I → M → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (e i).source)
    (rad diam : ℝ) (B : Set M)
    (small : ∀ i, ∀ x ∈ B, x ∈ tsupport (mask i) →
      ∀ y ∈ B, y ∈ tsupport (mask i) → dist (e i x) (e i y) ≤ diam)
    (names : ∀ i t θ, (Z i t θ).chart = e i) :
    let rooms := Finset.univ.filter (fun i : I => ∃ x ∈ B, x ∈ tsupport (mask i))
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let α := fun i t => freshRadialCenter (materialChartPart (e i) (mask i)) (c i t) rad
    let T := selectedSiteMaterial atoms Z α
    let live := Finset.univ.filter (fun a => ∃ x ∈ B, x ∈ (T a).chart.symm '' (T a).body)
    let k := ⌊(2*rad+diam)/(step:ℝ)⌋₊
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (c i t) rad) →
    live.card ≤ rooms.card * (r*((k+1)^n*rank)) ∧
    (∀ (jac : ∀ i, Fin (count i) → ℝ) (bill : ∀ i, Fin (count i) → angle i → ℝ)
      (width : ℝ), (selectedSiteRegister atoms Z jac α bill width).occupiedModes B ⊆ live) := by
  classical
  intro rooms c α T live k safe
  let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm
  have hit (a) (h : a ∈ live) :
      ∃ x ∈ B, x ∈ tsupport (mask (node a).1.1) ∧
        dist (e (node a).1.1 x) (c (node a).1.1 (node a).1.2) ≤ rad := by
    obtain ⟨x,hx,y,hy,eq⟩ := (Finset.mem_filter.mp h).2
    let i := (node a).1.1
    let t := (node a).1.2
    let θ := (atoms i t).point (node a).2.2
    obtain ⟨same,_,_,_,located,_⟩ :=
      freshRadialPhysical_safe (Z i t) (materialChartPart (e i) (mask i)) (c i t) rad
        (safe i t) θ
    have named : (T a).chart = e i := (congrArg base.chart same).trans (names i t θ)
    have close : y ∈ Metric.closedBall (c i t) rad := safe i t θ (located hy).1
    have member : y ∈ tsupport (materialChartPart (e i) (mask i)) := (located hy).2
    rw [materialChartPart_tsupport (e i) (mask i) (inside i)] at member
    obtain ⟨p,hp,rfl⟩ := member
    rw [named,(e i).left_inv (inside i hp)] at eq
    exact ⟨p,eq.symm ▸ hx,hp,Metric.mem_closedBall.mp close⟩
  constructor
  · refine live_address_count atoms window cw step r sheets idx upper k rank angular rooms live ?_ ?_
    · intro a ha
      obtain ⟨x,hx,exists_x,_⟩ := hit a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,exists_x⟩
    · intro a ha b hb same
      obtain ⟨x,hx,mx,lx⟩ := hit a ha
      obtain ⟨y,hy,my,ly⟩ := hit b hb
      have outer := (div_lt_iff₀ step.property).mp
        (show (2*rad+diam)/(step:ℝ) < ((k+1:ℕ):ℝ) by
          simpa only [Nat.cast_add,Nat.cast_one,k] using
            Nat.lt_floor_add_one ((2*rad+diam)/(step:ℝ)))
      refine lt_of_le_of_lt ?_ outer
      let u := e (node a).1.1 x
      let v := e (node b).1.1 y
      have mid : dist u v ≤ diam := by
        unfold u
        rw [same]
        exact small _ x hx (same ▸ mx) y hy my
      refine (dist_triangle _ u _).trans ?_
      refine (add_le_add (le_of_eq (dist_comm _ _)) (dist_triangle u v _)).trans ?_
      exact (add_le_add lx (add_le_add mid ly)).trans (by linarith)
  · intro jac bill width a ha
    obtain ⟨x,hx,realOrImag⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,
      selected_slot_support atoms Z jac α bill width a realOrImag⟩
#print axioms selected_room_bodies

/-- The lattice loss is paid explicitly. If additional room diameter or
angular cardinality is not prepaid, the preceding integer bound remains
valid but does not give a uniform price. -/
theorem selected_room_grid_price (cap rank : ℕ) (size β κ : ℝ)
    (sz : 0 ≤ size) (bn : 0 ≤ β) (kn : 0 ≤ κ)
    (h : ℝ) (hp : 0 < h) (h₁ : h ≤ 1) (d : Pos)
    (gap : (step:ℝ) = (d:ℝ)*h^κ) (diam : ℝ) :
    let rad := (d:ℝ)*(2/(2*Real.sqrt (h^β)))
    let k := ⌊(2*rad+diam)/(step:ℝ)⌋₊
    0 ≤ diam → diam ≤ size*rad →
    (((cap*(r*((k+1)^n*rank)):ℕ)):ℝ) ≤
      ((cap:ℝ)*r*rank*(size+3)^n)*h^(-((n:ℝ)*(κ+β/2))) := by
  intro rad k dn extent
  let loss := κ + β/2
  have cost : 1 ≤ h^(-loss) := by
    rw [←Real.rpow_zero h]
    exact Real.rpow_le_rpow_of_exponent_ge hp h₁ (by unfold loss; linarith)
  have pd : 0 < (d:ℝ) := d.property
  have ps : 0 < Real.sqrt (h^β) := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have rp : 0 < rad := by unfold rad; positivity
  have factor : rad/(step:ℝ) = h^(-loss) := by
    have split : h^loss = h^κ*Real.sqrt (h^β) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,←Real.rpow_add hp]
      congr 1
      unfold loss
      ring
    rw [Real.rpow_neg hp.le,split,gap]
    have hk := Real.rpow_pos_of_pos hp κ
    unfold rad
    field_simp
  have lattice : ((k+1:ℕ):ℝ) ≤ (size+3)*h^(-loss) := by
    rw [Nat.cast_add,Nat.cast_one]
    have floor : (k:ℝ) ≤ (2*rad+diam)/(step:ℝ) :=
      Nat.floor_le (div_nonneg (by positivity) step.property.le)
    have ext : (2*rad+diam)/(step:ℝ) ≤ (size+2)*h^(-loss) := by
      rw [←factor,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) step.property.le
    linarith
  have rows := pow_le_pow_left₀ (show (0:ℝ) ≤ ((k+1:ℕ):ℝ) from Nat.cast_nonneg _) lattice n
  rw [mul_pow,show (h^(-loss))^n = h^(-((n:ℝ)*(κ+β/2))) by
    rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
    congr 1
    unfold loss
    ring] at rows
  simp only [Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ (cap:ℝ)*(r*((((size+3)^n)*h^(-((n:ℝ)*(κ+β/2))))*rank)) := by gcongr
    _ = _ := by ring
#print axioms selected_room_grid_price

/-- The mask-overlap price suffices at an arbitrary observer, including
empty, boundary and zero-aperture cases. The bound is for the original
uncompressed angular address, not a reduced label. -/
theorem selected_live_cover (upper : ∀ i, sheets i ≤ r) (rank : ℕ) (angular : ∀ i t, (atoms i t).count ≤ rank)
    (e : I → OpenPartialHomeomorph M X) (mask : I → M → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (e i).source)
    (names : ∀ i t θ, (Z i t θ).chart = e i)
    (cap : ℕ) (overlap : ∀ p : M, (Finset.univ.filter
      (fun i : I => p ∈ tsupport (mask i))).card ≤ cap)
    (β κ : ℝ≥0) (d : Pos) (h₁ : base.amplitude ≤ 1)
    (gap : (step:ℝ) = (d:ℝ)*base.amplitude^(κ:ℝ))
    (jac : ∀ i, Fin (count i) → ℝ) (bill : ∀ i, Fin (count i) → angle i → ℝ)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) :
    let rad := (d:ℝ)*(2/(2*Real.sqrt (base.amplitude^(β:ℝ))))
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let α := fun i t => freshRadialCenter (materialChartPart (e i) (mask i)) (c i t) rad
    let T := selectedSiteMaterial atoms Z α
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (c i t) rad) →
    ∃ cover : MixedPrimaryCover (base.withMaterialPhases (phase ∘ Sum.swap) (wave ∘ Sum.swap))
        (selectedSiteRegister atoms Z jac α bill d),
      cover.countRate = (cap:ℝ≥0)*r*rank*3^n ∧
      cover.loss = (n:ℝ≥0)*(κ+β/2) ∧
      (∀ a, cover.source a = (T a).source ∧ cover.body a = (T a).body) := by
  intro rad c α T safe
  let rate := (cap:ℝ≥0)*r*rank*3^n
  let loss := (n:ℝ≥0)*(κ+β/2)
  have price (b : L) (z : X) (_ : z ∈ base.obs b) :
      ((activeIntegerPacketModes base.chart (fun a => (T a).source) (fun a => (T a).body)
        b z).card:ℝ) ≤ (rate:ℝ)*base.amplitude^(-(loss:ℝ)) := by
    let p := (base.chart b).symm z
    let rooms := Finset.univ.filter (fun i : I => ∃ x ∈ ({p} : Set M), x ∈ tsupport (mask i))
    let k := ⌊(2*rad+0)/(step:ℝ)⌋₊
    have small : ∀ i, ∀ x ∈ ({p}:Set M), x ∈ tsupport (mask i) →
        ∀ y ∈ ({p}:Set M), y ∈ tsupport (mask i) → dist (e i x) (e i y) ≤ 0 := by
      intro i x hx _ y hy _
      rw [Set.mem_singleton_iff.mp hx,Set.mem_singleton_iff.mp hy,dist_self]
    have room : rooms.card ≤ cap := by simpa [rooms] using overlap p
    have paid := (selected_room_bodies atoms window cw step r sheets idx Z upper rank angular e mask inside
      rad 0 {p} small names safe).1
    have count : (activeIntegerPacketModes base.chart (fun a => (T a).source) (fun a => (T a).body)
        b z).card ≤ cap*(r*((k+1)^n*rank)) := by
      refine le_trans ?_ (le_trans paid (Nat.mul_le_mul_right _ room))
      apply Finset.card_le_card
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,rfl,(Finset.mem_filter.mp ha).2⟩
    have cost := selected_room_grid_price (n := n) step r cap rank 0 (β:ℝ) (κ:ℝ) le_rfl
      β.property κ.property base.amplitude base.positive h₁ d gap 0 le_rfl (by simp)
    refine (Nat.cast_le.mpr count).trans ?_
    simpa only [rate,loss,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_add,NNReal.coe_div,
      NNReal.coe_natCast,NNReal.coe_ofNat,zero_add] using cost
  exact ⟨selected_relay_cover atoms Z jac α bill d phase wave rate loss price,
    rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
#print axioms selected_live_cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
