import CriticalEmbedding.Convergence.PhysicalAppendedMixedBand

/-! A single periodic address per live physical secondary atom.
Compression is only used within a selected word.  Equality of the
geometric representatives of two distinct words is never required. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister MeasureTheory
set_option maxHeartbeats 4500000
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
local notation "Row" => Key →₀ ℤ
variable {B : ℕ}

def fourthSpatialBucket (coarse : ℝ) (z : X) : Fin n → ℤ :=
  fun j ↦ ⌊z j / coarse⌋

def fourthSpatialKey (pos : 0 < B) (coarse : ℝ) (z : X) (idx : Fin n → ℤ) :=
  (residue pos idx, fourthSpatialBucket coarse z)

theorem fourth_bucket_coordinate {w : ℝ} (hw : 0 < w) {x y : X}
    (same : fourthSpatialBucket w x = fourthSpatialBucket w y) (j : Fin n) :
    |x j - y j| ≤ w := by
  have hx : ((⌊x j/w⌋:ℤ):ℝ) ≤ x j/w := Int.floor_le _
  have hy : ((⌊y j/w⌋:ℤ):ℝ) ≤ y j/w := Int.floor_le _
  have left := Int.lt_floor_add_one (x j/w)
  have right := Int.lt_floor_add_one (y j/w)
  have eq : ⌊x j/w⌋ = ⌊y j/w⌋ := congrFun same j
  rw [eq] at hx left
  have u := (le_div_iff₀ hw).mp hx
  have v := (le_div_iff₀ hw).mp hy
  have s := (div_lt_iff₀ hw).mp left
  have t := (div_lt_iff₀ hw).mp right
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fourth_bucket_distance {w : ℝ} (hw : 0 < w) {x y : X}
    (same : fourthSpatialBucket w x = fourthSpatialBucket w y) :
    dist x y ≤ Real.sqrt (n:ℝ) * w := by
  rw [dist_eq_norm]
  have each (k : Fin n) : ((x-y) k)^2 ≤ w^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos hw]
    exact fourth_bucket_coordinate hw same k
  have sum : ‖x-y‖^2 ≤ (n:ℝ)*w^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ each k)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hw.le)).mp
  simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using sum

/-- Count distinct representative keys in a halo. The input list can
contain arbitrarily many fine sites per key. -/
theorem fourth_local_representative_count {A Room : Type*} [Fintype Room] [DecidableEq Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (idx : A → Fin n → ℤ) (center : A → X) (origin : Room → X)
    (pos : 0 < B) {w halo : ℝ} (hw : 0 < w) (hn : 0 ≤ halo)
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (hit : ∀ a ∈ S, dist (center a) (origin (room a)) ≤ halo) :
    let key := fun a ↦ (room a,sheet a,angle a,fourthSpatialKey pos w (center a) (idx a))
    ((S.image key).card:ℝ) ≤ ((rooms*sheets*angles:ℕ):ℝ) *
      ((B:ℝ) * (2*(halo/w+1)+5))^n := by
  classical
  intro key
  let T := S.image key
  have spec (u : ↥T) :
      u.val.1 ∈ kept ∧ u.val.2.1 < sheets ∧ u.val.2.2.1 < angles ∧
      ∀ j, |origin u.val.1 j / w - (u.val.2.2.2.2 j:ℝ)| ≤ halo/w+1 := by
    rcases u with ⟨u,hu⟩
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨active a h, hs a h, ha a h, ?_⟩
    intro j
    let x := center a j
    let y := origin (room a) j
    have gap : |y-x| ≤ halo := by
      have v := PiLp.norm_apply_le (origin (room a)-center a) j
      have e : ‖origin (room a)-center a‖ ≤ halo := by
        rw [←dist_eq_norm,dist_comm]
        exact hit a h
      simpa only [x,y,PiLp.sub_apply,Real.norm_eq_abs] using v.trans e
    have step : |y/w-x/w| ≤ halo/w := by
      rw [←sub_div,abs_div,abs_of_pos hw]
      exact div_le_div_of_nonneg_right gap hw.le
    change |y/w - ((⌊x/w⌋:ℤ):ℝ)| ≤ halo/w+1
    obtain ⟨h₁,h₂⟩ := abs_le.mp step
    have lo := Int.floor_le (x/w)
    have hi := Int.lt_floor_add_one (x/w)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let J := ↥kept × Fin sheets × Fin angles × (Fin n → Fin B)
  let tag (u : ↥T) : J :=
    (⟨u.val.1,(spec u).1⟩,⟨u.val.2.1,(spec u).2.1⟩,
     ⟨u.val.2.2.1,(spec u).2.2.1⟩,u.val.2.2.2.1)
  let loc (u : ↥T) := u.val.2.2.2.2
  have inj : Injective (fun u : ↥T ↦ (tag u,loc u)) := by
    intro u v eq
    have locEq := congrArg Prod.snd eq
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p ↦ p.1.1.val) eq)
      (Prod.ext (congrArg (fun p ↦ p.1.2.1.val) eq)
        (Prod.ext (congrArg (fun p ↦ p.1.2.2.1.val) eq)
          (Prod.ext (congrArg (fun p ↦ p.1.2.2.2) eq) locEq)))
  have radius : 0 ≤ halo/w+1 := add_nonneg (div_nonneg hn hw.le) zero_le_one
  have count := primary_grid_card_of_real_coordinate_bounds (Finset.univ : Finset ↥T)
    tag loc inj (fun u j ↦ origin u.1.val j / w) radius (fun u _ ↦ (spec u).2.2.2)
  rw [Finset.card_univ,Fintype.card_coe] at count
  have tags : Fintype.card J ≤ rooms*sheets*angles*B^n := by
    simpa [J,Nat.mul_assoc,Fintype.card_fun] using Nat.mul_le_mul_right (B^n)
      (Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size))
  have tagsR : (Fintype.card J:ℝ) ≤ ((rooms*sheets*angles:ℕ):ℝ) * (B:ℝ)^n :=
    by exact_mod_cast tags
  rw [mul_pow,←mul_assoc]
  exact count.trans (mul_le_mul_of_nonneg_right tagsR (pow_nonneg (by positivity) _))

/-- Use the same modulus at every physical width. -/
def fourthLatticePeriod (n : ℕ) (h β : ℝ) : ℕ :=
  ⌈(4*Real.sqrt (n:ℝ)+1)*(h^(-β))^2⌉₊

theorem fourthLatticePeriod_spec (n : ℕ) {h β : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (nonneg : 0 ≤ β) :
    let B := fourthLatticePeriod n h β
    0 < B ∧
    (∀ d : ℝ, 0 < d → 2*((Real.sqrt (n:ℝ)*(d*(2/h^β)))/(d*h^β)) < B) ∧
    ∀ w A : ℝ, 0 < w → 0 ≤ A →
      (B:ℝ)*(2*(A*w*h^(-β)/w+1)+5) ≤
        ((4*Real.sqrt (n:ℝ)+2)*(2*A+7))*h^(-(3*β)) := by
  intro B
  let t := h^(-β)
  let c := Real.sqrt (n:ℝ)
  have tone : 1 ≤ t := by
    simpa only [t,Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hp small (neg_nonpos.mpr nonneg)
  have tp : 0 < t := zero_lt_one.trans_le tone
  have cn : 0 ≤ c := Real.sqrt_nonneg _
  have p : 0 < (4*c+1)*t^2 := by positivity
  have lo : (4*c+1)*t^2 ≤ (B:ℝ) := Nat.le_ceil _
  have hi : (B:ℝ) ≤ (4*c+1)*t^2+1 := (Nat.ceil_lt_add_one p.le).le
  have one : 1 ≤ t^2 := one_le_pow₀ tone
  have bn : (0:ℝ) < B := p.trans_le lo
  refine ⟨by exact_mod_cast bn,?_,?_⟩
  · intro d hd
    have scale : 2*((c*(d*(2/h^β)))/(d*h^β)) = 4*c*t^2 := by
      dsimp only [t]
      rw [Real.rpow_neg hp.le]
      field_simp [hd.ne',(Real.rpow_pos_of_pos hp β).ne'] <;> ring
    rw [scale]
    linarith only [lo,one]
  · intro w A hw hA
    have prod : A*w*h^(-β)/w = A*t := by
      dsimp only [t]
      field_simp [hw.ne'] <;> ring
    have power : h^(-(3*β)) = t^2*t := by
      dsimp only [t]
      rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
      congr 1 <;> push_cast <;> ring
    rw [prod,power]
    calc
      _ ≤ ((4*c+2)*t^2)*((2*A+7)*t) :=
        mul_le_mul (by linarith only [one,hi]) (by linarith only [tone])
          (by positivity) (by positivity)
      _ = _ := by dsimp only [c]; ring



#print axioms fourth_bucket_distance
#print axioms fourth_local_representative_count
#print axioms fourthLatticePeriod_spec

/-- No assumption on labels of dead slots. An old slot can only appear
at a point carrying one of its original letters. -/
private theorem joined_of_active (A W : Weight)
    (old : ∀ x j, (Sum.inr j : Key) ∉ A.occupiedLetters {x}) :
    Joined (A.appendModes W) W := by
  intro i x hx
  let pick := Fintype.equivFin (Fin A.weight.count ⊕ Fin W.weight.count)
  obtain ⟨l,rfl⟩ := pick.surjective i
  cases l with
  | inl a =>
    have live : x ∈ FreshRegister.body A a := by
      simpa only [FreshRegister.body,MixedPhysicalWeight.appendModes,pick,
        Equiv.symm_apply_apply, Sum.elim_inl] using hx
    left
    intro j
    have off : A.label a (.inr j) = 0 := by
      by_contra hit
      exact old x j (Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,x,Set.mem_singleton _,live⟩,Finsupp.mem_support_iff.mpr hit⟩)
    simpa only [MixedPhysicalWeight.appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inl]
      using off
  | inr w =>
    right
    refine ⟨w,?_,?_⟩
    · simp only [MixedPhysicalWeight.appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inr]
    · simpa only [FreshRegister.body,MixedPhysicalWeight.appendModes,pick,
        Equiv.symm_apply_apply,Sum.elim_inr] using hx

theorem compressed_joined (site : Site) (U V Z W C : Weight)
    (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (first : U.hasLetterOrder 1) (second : V.hasLetterOrder 2)
    (quad : site.uses V (site.forcing U U U 0))
    (cubic : site.uses Z (site.forcing U V U 1)) :
    Joined (V.appendModes W) W ∧ Joined (Z.appendModes C) C := by
  have noneHere (x : M) (j : ℕ) : (.inr j : Key) ∉ U.occupiedLetters {x} := by
    intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
    exact (Finsupp.mem_support_iff.mp ha) (by simp [old,Finsupp.single_apply])
  have noV (x : M) (j : ℕ) : (.inr j : Key) ∉ V.occupiedLetters {x} := by
    intro h
    have q := local_predecessors site U U V 0 (by decide) first
      (fun g ↦ False.elim ((by decide : ¬1 ≤ (0:Fin 3).val) g)) quad {x} h
    exact (Finset.mem_union.mp q).elim (noneHere x j) (noneHere x j)
  refine ⟨joined_of_active V W noV,joined_of_active Z C ?_⟩
  intro x j h
  have q := local_predecessors site U V Z 1 (by decide) first (fun _ ↦ second) cubic {x} h
  exact (Finset.mem_union.mp q).elim (noneHere x j) (noV x j)
#print axioms compressed_joined

/-- A total address outside the register costs no additional decision:
out-of-range letters are not in the support of the live row. -/
def codedWordKey {A : Type*} {N : ℕ} (slot : Fin N → A) : Key → ℕ ⊕ Option A
  | .inl i => .inl i
  | .inr i => .inr (if h : i < N then some (slot ⟨i,h⟩) else none)

private theorem coded_injective {A : Type*} {N : ℕ} (slot : Fin N → A) (m : Row)
    (range : ∀ i, m (.inr i) ≠ 0 → i < N)
    (pin : Set.InjOn slot {i : Fin N | m (.inr i.val) ≠ 0}) :
    Set.InjOn (codedWordKey slot) m.support := by
  rintro (i|i) hi (j|j) hj h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · simp [codedWordKey] at h
  · simp [codedWordKey] at h
  · have a := Finsupp.mem_support_iff.mp hi
    have b := Finsupp.mem_support_iff.mp hj
    have u := range i a
    have v := range j b
    have eq : slot ⟨i,u⟩ = slot ⟨j,v⟩ := by
      simpa only [codedWordKey,dif_pos u,dif_pos v,Sum.inr.injEq,Option.some.injEq] using h
    exact congrArg (fun l : Fin N ↦ (Sum.inr l.val : Key))
      (@pin ⟨i,u⟩ a ⟨j,v⟩ b eq)


/-- Equality of the signed sum for the *same* frequencies, before any
change to bucket-center frequencies. Also preserve multiplicity, the
absolute coefficient mass, the clocks and the fastest pair. -/
theorem compressed_sum {J : Type*} [DecidableEq J]
    (m : Row) (key : Key → J) (pin : Set.InjOn key m.support)
    (wave : Key → ℝ) (clock : J → ℝ) (same : ∀ i ∈ m.support, clock (key i) = wave i)
    {lo hi : ℝ} (band : ∀ i ∈ m.support, lo ≤ wave i ∧ wave i ≤ hi) :
    let r := m.mapDomain key
    r.support = m.support.image key ∧
    r.support.card = m.support.card ∧
    (∀ i ∈ m.support, r (key i) = m i) ∧
    (∑ j ∈ r.support, |(r j:ℝ)|) = (∑ i ∈ m.support, |(m i:ℝ)|) ∧
    (∀ j ∈ r.support, lo ≤ clock j ∧ clock j ≤ hi) ∧
    (∀ v : ℝ, ∀ f : J → StrongDual ℝ X,
      (∑ j ∈ r.support, ((r j:ℝ)*(v/clock j)) • f j) =
      ∑ i ∈ m.support, ((m i:ℝ)*(v/wave i)) • f (key i)) := by
  intro r
  have domain : r.support = m.support.image key := Finsupp.mapDomain_support_of_injOn m pin
  have price : ∀ i ∈ m.support, r (key i) = m i :=
    fun _ hi ↦ Finsupp.mapDomain_apply' (m.support : Set Key) m (Subset.refl _) pin hi
  refine ⟨domain,?_,price,?_,?_,?_⟩
  · rw [domain,Finset.card_image_of_injOn pin]
  · rw [domain,Finset.sum_image pin]
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [price i hi])
  · intro j hj
    rw [domain] at hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [same i hi]
    exact band i hi
  · intro v f
    rw [domain,Finset.sum_image pin]
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [price i hi,same i hi])
#print axioms compressed_sum

variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (window : I → Set (CriticalEmbedding.E n)) (cw : ∀ i, IsCompact (window i))
    (step : {s : ℝ // 0 < s})
    (sheets : I → ℕ) (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))


def selectedPeriodicKey (pos : 0 < B) (w : ℝ)
    (a : Fin (Fintype.card (selectedSiteLayout atoms))) :=
  let p := (Fintype.equivFin (selectedSiteLayout atoms)).symm a
  let t := idx p.1.1 p.1.2
  (p.1.1,t.1.val,p.2.2.val,
    fourthSpatialKey pos w (physicalLatticeSite (step:ℝ) t.2.val) (-t.2.val))

variable {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
variable (Z : ∀ i : I, Fin (count i) → angle i → FixedGaussianMaterial
  (show MixedPhysicalSite (ℕ ⊕ ℕ) L n M from base))

/-- The periodic word address is injective on this one physical row,
including U × C. A W × W interaction is covered because its two actual
letters have a common support point. No global injectivity is used. -/
theorem selected_periodic_key
    (e : I → OpenPartialHomeomorph M X) (mask : I → M → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (e i).source)
    (names : ∀ i t θ, (Z i t θ).chart = e i)
    (jac : ∀ i, Fin (count i) → ℝ) (bill : ∀ i, Fin (count i) → angle i → ℝ)
    (width rad w : ℝ) (pos : 0 < B) (sep : 2*(rad/(step:ℝ)) < (B:ℝ))
    (site : Site) (U V Z₀ C : Weight)
    (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (first : U.hasLetterOrder 1) (second : V.hasLetterOrder 2)
    (quad : site.uses V (site.forcing U U U 0))
    (cubic : site.uses Z₀ (site.forcing U V U 1))
    (o : L) (P : Finset Key) (O : Set X) (m : Row) :
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let α := fun i t => freshRadialCenter (materialChartPart (e i) (mask i)) (c i t) rad
    let W := secondary (selectedSiteRegister atoms Z jac α bill width)
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (c i t) rad) →
    site.uses C (site.forcing U W U 1) →
    m ∈ selectedReturnWordSet P 4 O (site.forcing U (V.appendModes W) (Z₀.appendModes C) 2 o) →
    Set.InjOn (codedWordKey (selectedPeriodicKey atoms window cw step sheets idx pos w))
      m.support := by
  intro c α W safe reply selected
  let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm
  let tag := fun a : selectedSiteLayout atoms =>
    (a.1.1, (idx a.1.1 a.1.2).1.val, a.2.2.val)
  let grid := fun a : selectedSiteLayout atoms => -(idx a.1.1 a.1.2).2.val
  have injective : Injective (fun a => (tag (node a),grid (node a))) := by
    intro u v eq
    apply node.injective
    suffices ∀ a b : selectedSiteLayout atoms,
        (tag a,grid a) = (tag b,grid b) → a = b from this _ _ eq
    rintro ⟨⟨i,t⟩,a,p⟩ ⟨⟨l,q⟩,b,r⟩ same
    have own : i = l := congrArg (fun x => x.1.1) same
    subst l
    have copy : (idx i t).1 = (idx i q).1 := Fin.ext (congrArg (fun x => x.1.2.1) same)
    have addr : (idx i t).2 = (idx i q).2 :=
      Subtype.ext (neg_injective (congrArg Prod.snd same))
    have hit := (idx i).injective (Prod.ext copy addr)
    subst q
    have tick : a = b := Subsingleton.elim _ _
    have angleEq : p = r := Fin.ext (congrArg (fun x => x.1.2.2) same)
    subst b; subst r; rfl
  have located (a : Fin W.weight.count) (x : M) (hx : x ∈ FreshRegister.body W a)
      (k : Fin n) :
      |(e (tag (node a)).1 x - nativeGridCenter (0:X) step (grid (node a))) k| ≤
        (step:ℝ)*(rad/(step:ℝ)) := by
    let i := (node a).1.1
    let t := (node a).1.2
    let θ := (atoms i t).point (node a).2.2
    let T := selectedSiteMaterial atoms Z α a
    obtain ⟨y,hy,eq⟩ := selected_slot_support atoms Z jac α bill width a hx
    obtain ⟨same,_,_,_,subset,_⟩ := freshRadialPhysical_safe (Z i t)
      (materialChartPart (e i) (mask i)) (c i t) rad (safe i t) θ
    have named : T.chart = e i := (congrArg base.chart same).trans (names i t θ)
    have close₀ := Metric.mem_closedBall.mp (safe i t θ (subset hy).1)
    have member : y ∈ tsupport (materialChartPart (e i) (mask i)) := (subset hy).2
    rw [materialChartPart_tsupport (e i) (mask i) (inside i)] at member
    obtain ⟨z,hz,rfl⟩ := member
    change T.chart.symm (e i z) = x at eq
    rw [named,(e i).left_inv (inside i hz)] at eq
    subst x
    rw [dist_eq_norm] at close₀
    have one := (PiLp.norm_apply_le (e i z-c i t) k).trans close₀
    rw [Real.norm_eq_abs] at one
    change |(e i z-nativeGridCenter (0:X) step (-(idx i t).2.val)) k| ≤ _
    rw [←physicalLatticeSite_original,mul_div_cancel₀ _ step.property.ne']
    exact one
  obtain ⟨q,s⟩ := compressed_joined site U V Z₀ W C old first second quad cubic
  have prev : ∀ i j, U.label i (.inr j) = 0 := by intro i j; simp [old,Finsupp.single_apply]
  have key : ∀ i, W.label i = Finsupp.single (.inr i.val) 1 := fun _ => rfl
  apply coded_injective
  · obtain ⟨_,_,_,z,_,u,v,active⟩ := selectedReturnWordSet_spec selected
    intro j hj
    obtain ⟨a,eq,_⟩ := (live_slot site U (V.appendModes W) (Z₀.appendModes C) W C
      prev key q s reply o z u v m active j hj).2
    exact eq ▸ a.isLt
  · have pin := selected_injective site U (V.appendModes W) (Z₀.appendModes C) W C
      prev key q s reply (fun a => tag (node a)) (fun t x => e t.1 x)
      (fun _ => (0:X)) (fun _ => step) (fun a => grid (node a)) injective pos
      (fun _ => rad/(step:ℝ)) (fun _ => sep) located o P O m selected
    intro i hi j hj same
    refine @pin i hi j hj (Prod.ext ?_ (congrArg (fun t => t.2.2.2.1) same))
    have ownerEq := congrArg Prod.fst same
    exact Prod.ext ownerEq
      (Prod.ext (congrArg (fun t => t.2.1) same) (congrArg (fun t => t.2.2.1) same))
#print axioms selected_periodic_key


/-- The period is independent of d.  The real support radius in this
branch is d / sqrt(h^β), not the diameter of the older halo. -/
theorem selected_period_gap (hn : 1 ≤ n) {h β d : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (bp : 0 ≤ β) (dp : 0 < d)
    (step : Pos) (mesh : (step:ℝ) = d*h^β) :
    2*((d*(2/(2*Real.sqrt (h^β))))/(step:ℝ)) < (fourthLatticePeriod n h β : ℝ) := by
  have ux : 1 ≤ Real.sqrt (n:ℝ) := by
    have base : (1:ℝ) ≤ n := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt base
  have g := Real.rpow_pos_of_pos hp β
  have lower : h^β ≤ Real.sqrt (h^β) := by
    rw [Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow_of_exponent_ge g (Real.rpow_le_one hp.le small bp)
      (show (1/(2:ℝ)) ≤ 1 by norm_num)
  have twice : h^β ≤ 2*Real.sqrt (h^β) := by linarith
  have s : d*(2/(2*Real.sqrt (h^β))) ≤ Real.sqrt (n:ℝ)*(d*(2/h^β)) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) g twice) dp.le).trans
      (le_mul_of_one_le_left (by positivity) ux)
  rw [mesh]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s (mul_pos dp g).le)
    (by norm_num)).trans_lt ((fourthLatticePeriod_spec n hp small bp).2.1 d dp)
#print axioms selected_period_gap

/-- Here the original phase rates are transported by the same code that
compresses the frequency summands. The caller still pays the variation
of the geometry when replacing a true position by a fixed representative. -/
theorem selected_compressed_word {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hn : 1 ≤ n) {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (later : Key → ℝ) (e : I → OpenPartialHomeomorph M X) (mask : I → M → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (e i).source)
    (names : ∀ i t θ, (Z i t θ).chart = e i)
    (jac : ∀ i, Fin (count i) → ℝ) (bill : ∀ i, Fin (count i) → angle i → ℝ)
    (site : Site) (U V Z₀ C : Weight)
    (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (paid : ∀ i : Fin U.weight.count,
      later (.inl i.val) = h^(blockExponent stage) ∨
      later (.inl i.val) = h^(blockExponent stage+2*par.β))
    (first : U.hasLetterOrder 1) (second : V.hasLetterOrder 2)
    (quad : site.uses V (site.forcing U U U 0))
    (cubic : site.uses Z₀ (site.forcing U V U 1))
    (o : L) (P : Finset Key) (room : Set M) (O : Set X) (m : Row) :
    let e₀ := blockExponent stage
    let σ := fourthExitSlope stage
    let d := Real.sqrt (h^(e₀+2*σ))
    let rad := d*(2/(2*Real.sqrt (h^par.β)))
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let α := fun i t => freshRadialCenter (materialChartPart (e i) (mask i)) (c i t) rad
    let A := selectedSiteRegister atoms Z jac α bill d
    let W := secondary A
    let wave := selectedSiteWaves atoms d (later ∘ Sum.swap) ∘ Sum.swap
    let pos := (fourthLatticePeriod_spec n hp small par.beta_pos.le).1
    let code := codedWordKey
      (selectedPeriodicKey atoms window cw step sheets idx pos (Real.sqrt (h^e₀)))
    let r := m.mapDomain code
    let clock := fun l : ℕ ⊕ Option (I × ℕ × ℕ × (Fin n → Fin (fourthLatticePeriod n h par.β)) ×
      (Fin n → ℤ)) => Sum.elim (fun i => later (.inl i)) (fun _ => d^2) l
    (step:ℝ) = d*h^par.β →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (c i t) rad) →
    site.uses C (site.forcing U W U 1) →
    P ⊆ occupiedFeedbackPalette U (V.appendModes W) (Z₀.appendModes C) 2 room →
    m ∈ selectedReturnWordSet P 4 O (site.forcing U (V.appendModes W) (Z₀.appendModes C) 2 o) →
    r.support = m.support.image code ∧
    r.support.card = m.support.card ∧ (∀ i ∈ m.support, r (code i) = m i) ∧
    (∑ j ∈ r.support, |(r j:ℝ)|) ≤ 4 ∧
    (∀ j ∈ r.support, h^(e₀+2*σ) ≤ clock j ∧ clock j ≤ h^e₀) ∧
    (∀ v : ℝ, ∀ f : (ℕ ⊕ Option (I × ℕ × ℕ × (Fin n → Fin (fourthLatticePeriod n h par.β)) ×
      (Fin n → ℤ))) → StrongDual ℝ X,
      (∑ j ∈ r.support, ((r j:ℝ)*(v/clock j)) • f j) =
      ∑ i ∈ m.support, ((m i:ℝ)*(v/wave i)) • f (code i)) := by
  intro e₀ σ d rad c α A W wave pos code r clock mesh safe reply sub selected
  have gap := selected_period_gap hn hp small par.beta_pos.le
    (show 0 < d from Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)) step mesh
  have pin : Set.InjOn code m.support :=
    selected_periodic_key atoms window cw step sheets idx Z e mask inside names
      jac bill d rad (Real.sqrt (h^e₀)) pos gap site U V Z₀ C old first second
      quad cubic o P O m safe reply selected
  obtain ⟨_,letters,mass,_⟩ := selectedReturnWordSet_spec selected
  rw [local_appended_palette site U V Z₀ A C first second quad cubic reply room] at sub
  have rate (i) (hi : i ∈ m.support) :=
    selected_clock_palette atoms par hp small later U A old rfl paid room i (sub (letters hi))
  have same : ∀ i ∈ m.support, clock (code i) = wave i := by
    rintro (i|i) hi
    · rfl
    · exact ((rate _ hi).2.2 i rfl).2.symm
  obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩ := compressed_sum (n:=n) m code pin wave clock same
    (lo:=h^(e₀+2*σ)) (hi:=h^e₀) (fun i hi ↦ ⟨(rate i hi).1,(rate i hi).2.1⟩)
  exact ⟨q₁,q₂,q₃,q₄.trans_le (by simpa only [Nat.cast_ofNat] using mass),q₅,q₆⟩
#print axioms selected_compressed_word


/-- Only distinct periodic representatives are charged. Uniformity
requires the stated owner bound and the common *coarse* halo in each
owner's own coordinates. This is not an estimate for an arbitrary
set of charts or for the number of fine positions in that halo. -/
theorem selected_periodic_halo [DecidableEq I]
    {h β w A : ℝ} (hp : 0 < h) (small : h ≤ 1) (bn : 0 ≤ β) (hw : 0 < w) (hn : 0 ≤ A)
    (kept : Finset I) (rooms copies angles : ℕ) (size : kept.card ≤ rooms)
    (ranks : ∀ i, sheets i ≤ copies)
    (card : ∀ i t, (atoms i t).count ≤ angles)
    (origin : I → X)
    (S : Finset (Fin (Fintype.card (selectedSiteLayout atoms)))) :
    let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm
    let owner := fun a ↦ (node a).1.1
    let grid := fun a ↦ (idx (owner a) (node a).1.2).2.val
    let pos := (fourthLatticePeriod_spec n hp small bn).1
    let addr := selectedPeriodicKey atoms window cw step sheets idx pos w
    (∀ a ∈ S, owner a ∈ kept) →
    (∀ a ∈ S, dist (physicalLatticeSite (step:ℝ) (grid a)) (origin (owner a)) ≤ A*w*h^(-β)) →
    ((S.image addr).card:ℝ) ≤
      (((rooms*copies*angles:ℕ):ℝ)*((4*Real.sqrt (n:ℝ)+2)*(2*A+7))^n)*
      h^(-((n:ℝ)*(3*β))) := by
  intro node owner grid pos addr active hit
  let sheet := fun a => (idx (owner a) (node a).1.2).1.val
  let angleAt := fun a => (node a).2.2.val
  let center := fun a => physicalLatticeSite (step:ℝ) (grid a)
  have cost := fourth_local_representative_count S kept owner sheet angleAt
    (fun a ↦ -grid a) center origin pos hw (show 0 ≤ A*w*h^(-β) by positivity)
    rooms copies angles size active
    (fun a _ ↦ (idx (owner a) (node a).1.2).1.isLt.trans_le (ranks _))
    (fun a _ ↦ (node a).2.2.isLt.trans_le (card _ _)) hit
  have per := (fourthLatticePeriod_spec n hp small bn).2.2 w A hw hn
  have amount := pow_le_pow_left₀ (by positivity) per n
  conv_rhs at amount => rw [mul_pow]
  rw [show (h^(-(3*β)))^n = h^(-((n:ℝ)*(3*β))) by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
    congr 1; ring] at amount
  rw [mul_assoc]
  exact cost.trans (mul_le_mul_of_nonneg_left amount (Nat.cast_nonneg _))
#print axioms selected_periodic_halo

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
