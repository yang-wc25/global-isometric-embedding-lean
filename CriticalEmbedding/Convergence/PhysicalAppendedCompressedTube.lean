import CriticalEmbedding.Convergence.PhysicalAppendedReferenceTube
import CriticalEmbedding.Convergence.PhysicalAppendedCompressedWords

/-! Transfer a common packet draw to the actual phase sum at an ordinary
mixed center. Distinguish the exact push-forward identity, the geometric
displacement of a representative, and the resulting analytic debit. -/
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
local notation "Row" => Key →₀ ℤ
open Metric
open CriticalEmbedding.NewBatch09

section Geometry

variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (window : I → Set (CriticalEmbedding.E n)) (cw : ∀ i, IsCompact (window i))
    (step : {s : ℝ // 0 < s})
    (sheets : I → ℕ) (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))

variable {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
variable (Z : ∀ i : I, Fin (count i) → angle i → FixedGaussianMaterial
  (show MixedPhysicalSite (ℕ ⊕ ℕ) L n M from base))

private theorem compressed_span (hn : 1 ≤ n)
    {w d t : ℝ} (wp : 0 < w) (dp : 0 < d) (lower : d ≤ w) (tp : 0 < t) (small : t ≤ 1) :
    d*(2/(2*Real.sqrt t))+Real.sqrt (n:ℝ)*w ≤ Real.sqrt (n:ℝ)*(w*(2/t)) := by
  have nt : 1 ≤ Real.sqrt (n:ℝ) := by
    have base : (1:ℝ) ≤ n := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt base
  have gt : t ≤ Real.sqrt t := by
    have p := (Real.sqrt_le_sqrt small).trans_eq Real.sqrt_one
    calc
      _ = (Real.sqrt t)^2 := (Real.sq_sqrt tp.le).symm
      _ ≤ _ := by rw [sq]; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) p
  have one : d*(2/(2*Real.sqrt t)) ≤ Real.sqrt (n:ℝ)*(w/t) := by
    calc
      _ = d/Real.sqrt t := by
        have rp : 0 < Real.sqrt t := Real.sqrt_pos.mpr tp
        field_simp
      _ ≤ w/t := (div_le_div_of_nonneg_left dp.le tp gt).trans
        (div_le_div_of_nonneg_right lower tp.le)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) nt
  have two : w ≤ w/t := (le_div_iff₀ tp).2 (mul_le_of_le_one_right wp.le small)
  exact (add_le_add one (mul_le_mul_of_nonneg_left two (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- For an actual live atom and any representative of its periodic key,
the old cutoff covers even the extra coarse-bucket displacement. The
owner, copy and angle are literal equalities before prices are compared. -/
theorem compressed_slot_contact {B : ℕ} (pos : 0 < B) (hn : 1 ≤ n)
    {w d t : ℝ} (wp : 0 < w) (dp : 0 < d) (lower : d ≤ w) (tp : 0 < t) (small : t ≤ 1)
    (e : I → OpenPartialHomeomorph M X) (mask : I → M → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (e i).source)
    (names : ∀ i p θ, (Z i p θ).chart = e i)
    (jac : ∀ i, Fin (count i) → ℝ) (bill : ∀ i, Fin (count i) → angle i → ℝ) :
    let rad := d*(2/(2*Real.sqrt t))
    let c := fun i p => physicalLatticeSite (step:ℝ) (idx i p).2.val
    let α := fun i p => freshRadialCenter (materialChartPart (e i) (mask i)) (c i p) rad
    let W := secondary (selectedSiteRegister atoms Z jac α bill d)
    let K₀ := selectedPeriodicKey atoms window cw step sheets idx pos w
    let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm
    (∀ i p θ, (Z i p θ).body ⊆ Metric.closedBall (c i p) rad) →
    ∀ a b : Fin (Fintype.card (selectedSiteLayout atoms)), K₀ a = K₀ b →
    let i := (node a).1.1
    let j := (node b).1.1
    let p := (node a).1.2
    let q := (node b).1.2
    i = j ∧ (idx i p).1.val = (idx j q).1.val ∧
    (node a).2.2.val = (node b).2.2.val ∧ dist (c i p) (c j q) ≤ Real.sqrt (n:ℝ)*w ∧
    ∀ x ∈ FreshRegister.body W a, x ∈ tsupport (mask i) ∧
      dist (e i x) (c j q) ≤ Real.sqrt (n:ℝ)*(w*(2/t)) := by
  intro rad c α W K₀ node safe a b eq i j p q
  have cells : fourthSpatialBucket w (c i p) = fourthSpatialBucket w (c j q) :=
    congrArg (fun v ↦ v.2.2.2.2) eq
  have diff := fourth_bucket_distance wp cells
  have sameOwner := congrArg Prod.fst eq
  refine ⟨sameOwner,congrArg (fun v ↦ v.2.1) eq,
    congrArg (fun v ↦ v.2.2.1) eq,diff,?_⟩
  intro x hx
  let T := selectedSiteMaterial atoms Z α a
  let θ := (atoms i p).point (node a).2.2
  obtain ⟨y,hy,ident⟩ := selected_slot_support atoms Z jac α bill d a hx
  obtain ⟨same,_,_,_,located,_⟩ :=
    freshRadialPhysical_safe (Z i p) (materialChartPart (e i) (mask i)) (c i p) rad
      (safe i p) θ
  have named : T.chart = e i := (congrArg base.chart same).trans (names i p θ)
  have bound := Metric.mem_closedBall.mp (safe i p θ (located hy).1)
  have member : y ∈ tsupport (materialChartPart (e i) (mask i)) := (located hy).2
  rw [materialChartPart_tsupport (e i) (mask i) (inside i)] at member
  obtain ⟨z,hz,rfl⟩ := member
  change T.chart.symm (e i z) = x at ident
  rw [named,(e i).left_inv (inside i hz)] at ident
  subst x
  exact ⟨hz,(dist_triangle _ (c i p) _).trans ((add_le_add bound diff).trans
    (compressed_span hn wp dp lower tp small))⟩
#print axioms compressed_slot_contact

end Geometry


/-- Pull the actual chord readout back to the finite raw selection.
The exact representative sum is isolated before the rate estimate. -/
theorem compressed_frequency_drift {I : Type*} [Fintype I] [DecidableEq I] (slots : I → ℕ)
    (m : Row) (wave : Key → ℝ)
    (addr : Key → Σ i, Fin (slots i)) (pin : Set.InjOn addr m.support)
    (clock : (Σ i, Fin (slots i)) → ℝ)
    (same : ∀ a ∈ m.support, clock (addr a) = wave a)
    {v : ℝ} (vp : 0 < v) (fast : ∀ a ∈ m.support, v ≤ wave a)
    (mass : (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4)
    (freq : Key → StrongDual ℝ X)
    (common : (Σ i, Fin (slots i)) → StrongDual ℝ X)
    (err : ℝ) (nonneg : 0 ≤ err)
    (nearby : ∀ a ∈ m.support, dist (freq a) (common (addr a)) ≤ err) :
    let r := m.mapDomain addr
    let ξ := ∑ j ∈ r.support, ((r j:ℝ)*(v/clock j)) • common j
    ξ = ∑ a ∈ m.support, ((m a:ℝ)*(v/wave a)) • common (addr a) ∧
    dist (∑ a ∈ m.support, ((m a:ℝ)*(v/wave a)) • freq a) ξ ≤ 4*err := by
  intro r ξ
  have pin₀ : r.support = m.support.image addr := Finsupp.mapDomain_support_of_injOn m pin
  have eq (a) (ha : a ∈ m.support) : r (addr a) = m a :=
    Finsupp.mapDomain_apply' (m.support : Set Key) m (Subset.refl _) pin ha
  have read : ξ = ∑ a ∈ m.support, ((m a:ℝ)*(v/wave a)) • common (addr a) := by
    unfold ξ
    rw [pin₀,Finset.sum_image pin]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [eq a ha,same a ha]
  refine ⟨read,?_⟩
  rw [read,dist_eq_norm,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have cap : (∑ a ∈ m.support, |(m a:ℝ)| * err) ≤ 4*err := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right mass nonneg
  refine (Finset.sum_le_sum ?_).trans cap
  intro a ha
  have positive := vp.trans_le (fast a ha)
  have bound := (div_le_one positive).mpr (fast a ha)
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos vp positive)]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) bound)
    (by rw [←dist_eq_norm]; exact nearby a ha) (norm_nonneg _) (abs_nonneg _)
#print axioms compressed_frequency_drift

/-- A single advance choice, valid at all the actual owner centers.
The packet reference is read on the same raw angular address, not
with a second independent sample. -/
theorem compressed_center_reserve (n stage : ℕ) (K : ℝ) (hk : 0 ≤ K)
    (C lip ray fraction : ℝ) (cp : 0 < C) (nonneg : 0 ≤ lip)
    (rn : 0 ≤ ray) (fp : 0 < fraction) :
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (entry:ℝ) →
    let par := physicalSamplingParameters n stage K hk
    let e := blockExponent stage
    let σ := fourthExitSlope stage
    let wb := 33*h^(e/2-e/640)/128
    let d := Real.sqrt (h^(e+2*σ))
    let ρ := h^(2*σ)
    let Δ := (ρ^2*h^par.η)/C
    let R := Real.sqrt (n:ℝ)*(Real.sqrt (h^e)*(2/h^par.β))
    let fee := ray*((lip*d+R)/wb)
    0 < wb ∧ wb ≤ 1 ∧ 0 < Δ ∧ 0 ≤ fee ∧ 4*fee ≤ fraction*Δ ∧
    ∀ v, 0 ≤ v → v ≤ h^e → Real.sqrt v ≤ Δ ∧ Real.sqrt v ≤ 1 := by
  obtain ⟨entry,paid⟩ := mixed_reference_threshold n stage K hk C lip (4*ray*C/fraction)
    cp nonneg (by positivity)
  refine ⟨entry,?_⟩
  intro h hp hs low par e σ wb d ρ Δ R fee
  obtain ⟨pos,thin,_,relative,motion⟩ := paid h hp hs low
  have width : 0 < Δ := by unfold Δ ρ; positivity
  refine ⟨pos,thin,width,?_,?_,?_⟩
  · unfold fee R d; positivity
  · calc
      4*fee = (fraction/C)*((4*ray*C/fraction)*((lip*d+R)/wb)) := by
        unfold fee
        field_simp
      _ ≤ (fraction/C)*(ρ^2*h^par.η) := mul_le_mul_of_nonneg_left
        (motion R (Or.inl le_rfl)) (by positivity)
      _ = fraction*Δ := by unfold Δ; ring
  intro v vn high
  have small : Real.sqrt v ≤ 1 := (Real.sqrt_le_sqrt (high.trans
    (Real.rpow_le_one hp.le hs (blockExponent_pos stage).le))).trans_eq Real.sqrt_one
  have within : Real.sqrt v ≤ Δ/2 :=
    (show Real.sqrt v ≤ Real.sqrt v / wb from
      (le_div_iff₀ pos).2 (mul_le_of_le_one_right (Real.sqrt_nonneg _) thin)).trans (relative v vn high)
  exact ⟨within.trans (by linarith),small⟩
#print axioms compressed_center_reserve


section Carrier
variable {q : ℕ} {S F J : Type*}
  [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E q
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Feed the same representative sum directly to the carrier of this
cell. The determinant input is the true center test with this exact
kernel reading; no nearby determinant is substituted for it. -/
theorem compressed_material_center {I : Type*} [Fintype I] [DecidableEq I]
    (slots : I → ℕ) (site : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ) (N₁ : 1 ≤ N)
    (i : L) (label : Row) (o : X) (r exponent Δ : ℝ) (hr : 0 ≤ r)
    (domain : Set X) (op : IsOpen domain) (inside : closedBall o r ⊆ domain) (seen : closedBall o r ⊆ site.obs i)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (B : TransferBlock) (book : CorrectionSourceObservation site.atlas B N)
    (src : Key → L) (letter : Key → StrongDual ℝ X) (offset : Key → ℝ) (price : ℝ≥0)
    (letterPaid : ∀ l ∈ label.support, ‖letter l‖ ≤ price)
    (active : ∀ z ∈ closedBall o r, ∀ l ∈ label.support, src l ∈ site.atlas.part.fintsupport ((site.chart i).symm z))
    (germs : ∀ z ∈ closedBall o r, ∀ l ∈ label.support, site.phase i l =ᶠ[𝓝 z]
      materialAffinePhase site.atlas site.center site.scale (src l) (letter l) (offset l) ∘ ((site.chart i).symm : X → M))
    (smooth : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (site.phase i l) domain) :
    let t := max 1 (B.transitionPrice:ℝ)
    let w := site.amplitude^exponent
    let ell := Real.sqrt w
    let map := site.G ∘ ((site.chart i).symm : X → M)
    let row := physicalMaterialShapeRow j site.slope map frame strength o
    let ξ := ∑ a ∈ label.support, ((label a:ℝ)*(w/site.wavelength i a)) • fderiv ℝ (site.phase i a) o
    (price:ℝ)*t ≤ R.phase → (price:ℝ)*t^(N+1) ≤ R.phaseJet → (price:ℝ)*(B.transitionPrice:ℝ)^2 ≤ C.hessian →
    ell ≤ 1 → ell ≤ Δ → (∀ a ∈ label.support, w ≤ site.wavelength i a) →
    (∑ a ∈ label.support, |(label a:ℝ)|) ≤ 4 →
    ∀ (e : row.ker ≃ₗᵢ[ℝ] F) (addr : Key → Σ a, Fin (slots a))
      (clock : (Σ a, Fin (slots a)) → ℝ)
      (freq : (Σ a, Fin (slots a)) → StrongDual ℝ X)
      (err : ℝ),
    let m := label.mapDomain addr
    let ξ₀ := ∑ a ∈ m.support, ((m a:ℝ)*(w/clock a)) • freq a
    Set.InjOn addr label.support →
    (∀ a ∈ label.support, clock (addr a) = site.wavelength i a) →
    0 ≤ err → 4*err ≤ (C.spectralFraction j β u R:ℝ)*Δ →
    (∀ a ∈ label.support, dist (fderiv ℝ (site.phase i a) o) (freq (addr a)) ≤ err) →
    ‖Complex.ofRealCLM.comp ξ₀‖+1 ≤ C.angles →
    2*Δ ≤ |(Matrix.det (fun k l ↦ normedMixedStressPencil j row ξ₀ (β l) (e.symm (u k))))| →
    (∀ z ∈ closedBall o r, (∑ l : Fin q, ‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map (physicalShapeColumns frame strength l)) z‖) ≤ C.rowSlope) →
    PhysicalSourceRowGeometry j site.slope map frame strength domain (closedBall o r) ell (Δ/2) N
      R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
    ∃ source : MaterialGridCarrierSource (q := q) site j β u R C N i label o r exponent Δ,
      source.nominal = ξ₀ ∧ source.frame = frame ∧ source.strength = strength ∧
      source.domain = domain ∧ dist ξ ξ₀ ≤ (C.spectralFraction j β u R:ℝ)*Δ := by

  intro t w ell G row ξ p₁ p₂ p₃ small fits fast mass e addr clock freq err m ξ₀
    pin same nonneg budget variation seenAngles spectral slope shape
  have drift : dist ξ ξ₀ ≤ (C.spectralFraction j β u R:ℝ)*Δ :=
    (compressed_frequency_drift slots label (site.wavelength i) addr pin clock same
      (Real.rpow_pos_of_pos site.positive exponent) fast mass
      (fun l => fderiv ℝ (site.phase i l) o) freq err nonneg variation).2.trans budget
  exact ⟨MaterialGridCarrierSource.of_material_center site j β u R C N N₁ i label o r exponent
    Δ hr domain op inside seen frame strength B book src letter offset price letterPaid active
    germs smooth p₁ p₂ p₃ small fits fast e ξ₀ seenAngles drift spectral slope shape,
    rfl,rfl,rfl,rfl,drift⟩
#print axioms compressed_material_center

open Convergence.FourthPolarization Installation.FiniteInstallationFamily

/-- Change only the *fourth* mask. The material domain (including its
closed-ball inclusion), frame, kernel reading, smooth phases, three
jet tables and the two center inequalities do not mention a partition
weight. This deliberately gives no membership in the NEW active cover. -/
theorem compressed_fourth_owner (site : Site)
    {m : ℕ} {A : Type*} {collar : PrefixChartCollars site.atlas m} {opens : A → Set M}
    {rooms : FundedPolarChartCover site.atlas collar opens} (p : FourthOwners rooms)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ)
    (i : L) (label : Row) (o : X) (r exponent Δ : ℝ)
    (source : MaterialGridCarrierSource (q:=q) site j β u R C N i label o r exponent Δ) :
    let T := FourthOwners.site site p
    ∃ moved : MaterialGridCarrierSource (q:=q) T j β u R C N i label o r exponent Δ,
      moved.domain = source.domain ∧ moved.nominal = source.nominal ∧
      moved.frame = source.frame ∧ moved.strength = source.strength ∧
      HEq moved.referenceBasis source.referenceBasis ∧
      T.phase i = site.phase i ∧ T.wavelength i = site.wavelength i ∧
      materialGridCenterCarrier T i label exponent o =
        materialGridCenterCarrier site i label exponent o := by
  intro T
  exact ⟨⟨source.domain, source.openDomain, source.readingDomain, source.frame,
    source.strength, source.referenceBasis, source.nominal, source.angleBound,
    source.centerCost, source.spectrum, source.fastest, source.phaseSmooth,
    source.phaseFirst, source.hessian, source.phaseJets, source.rowSlope, source.material⟩,
    rfl,rfl,rfl,rfl,HEq.rfl,rfl,rfl,rfl⟩
#print axioms compressed_fourth_owner

end Carrier
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
