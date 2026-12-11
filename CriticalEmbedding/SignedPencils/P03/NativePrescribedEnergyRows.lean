import CriticalEmbedding.SignedPencils.P03.NativeFiniteCompressionSeed

/-!
# Prescribed radii in the native fixed-slow compression

At one material point and pulse the prescribed radii are constants in the
angular equations. They multiply the individual masked rows in the
scalar incidence. The parameter is elected in that weighted incidence
on the original kernel, retaining one choice for every angle.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct InnerProductSpace AtlasParameterInstances

open CriticalEmbedding.Stress SignedPencilScratch

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open Function

section Coefficients

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Marks" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" x:arg => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private local instance (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi
local notation "Slab" => (M×Icc lo hi)
local notation "Paid" => PaidMark n M lo hi
local notation "Held" => NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation:max "Rows" T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Sols" => terminalSolvedScalars «D» raw z m ρ θ ds ε

local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Lift" => (Fin (n/20) → ℝ)
local notation "Frame" => (Fin (2*n-1) → ℝ)
local notation "Holds" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

/-- Coefficient on the prescribed sphere in the actual normal fiber. -/
def nativeRadiusColumn (w : OldLine n → ℝ) (x : M) (a : Par) (j : OldLine n) :
    FourEnergy →ₗ[ℝ] Nrm x := w j • seed.parameterNormal x (a j)

theorem nativeRadiusColumn_ambient (w : OldLine n → ℝ) (x : M) (a : Par) (j : OldLine n)
    (v : FourEnergy) :
    (nativeRadiusColumn seed w x a j v : ReferenceAmbient n)=w j • seed.deformed a j x v := rfl

theorem nativeRadiusColumn_range (w : OldLine n → ℝ) (x : M) (a : Par) (j : OldLine n)
    (hw : w j ≠ 0) :
    (nativeRadiusColumn seed w x a j).range=(seed.parameterNormal x (a j)).range :=
  LinearMap.range_smul _ _ hw

/-- The Frobenius energy in the original acceleration coordinates is exactly
the prescribed squared radius. The radius can depend on the material and pulse. -/
theorem nativeRadiusColumn_energy (w : OldLine n → ℝ) (x : M) (a : Par) (j : OldLine n) :
    (∑ k : Fin 4, ‖nativeRadiusColumn seed w x a j (EuclideanSpace.single k 1)‖^2)=(w j)^2 := by
  have h := seed.deformed_energy a j x
  rw [acceleration_energy_identity] at h
  calc
    _ = ∑ k : Fin 4, (w j)^2 * ‖seed.deformed a j x (EuclideanSpace.single k 1)‖^2 := by
      apply Finset.sum_congr rfl
      intro k _
      change ‖w j • seed.deformed a j x (EuclideanSpace.single k 1)‖^2=_
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    _ = _ := by rw [← Finset.mul_sum]; erw [h]; rw [mul_one]

theorem nativeRadiusColumn_fourier_energy (w : OldLine n → ℝ) (x : M) (a : Par) (j : OldLine n) :
    (1/2 : ℝ) * ∑ k : Fin 4, ‖accelerationColumn (nativeRadiusColumn seed w x a j) k‖^2 /
      (residualFrequency k)^2 = (w j)^2 :=
  (acceleration_energy_identity _).trans (nativeRadiusColumn_energy seed w x a j)

theorem nativeRadiusColumn_frobenius (w : OldLine n → ℝ) (x : M) (a : Par) (j : OldLine n)
    (hw : 0 ≤ w j) : ‖fourEnergyColumns (nativeRadiusColumn seed w x a j)‖=w j := by
  have lhs := energyColumn_norm_sq (nativeRadiusColumn seed w x a j)
  have e := nativeRadiusColumn_energy seed w x a j
  change ‖fourEnergyColumns (nativeRadiusColumn seed w x a j)‖^2 = ∑ k : Fin 4, _ at lhs
  nlinarith [lhs.trans e,norm_nonneg (fourEnergyColumns (nativeRadiusColumn seed w x a j))]

/-- The test is the original masked physical operator on the full original
measured kernel. The radii alter its coefficient vectors at each label. -/
def nativeRadiusCompression (w : OldLine n → ℝ) (a : Par) (p : Paid) :
    (Held p).ker →ₗ[ℝ] Nrm p.1 :=
  (NativeStress.originalFourierResidual «D» raw z sf ds p.1
    (nativeRadiusColumn seed w p.1 a) p.2.1).domRestrict (Held p).ker

local notation "Rad" => nativeRadiusCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code

theorem nativeRadiusCompression_apply (w : OldLine n → ℝ) (a : Par) (p : Paid)
    (Q : (Held p).ker) :
    Rad w a p Q = ∑ j, (w j * originalMaskedOptional «D» raw z sf ds p.1 j Q.val) •
      seed.parameterNormal p.1 (a j) (integerEnergyValue z.oldRows p.2.1 j) := by
  unfold nativeRadiusCompression NativeStress.originalFourierResidual
  simp only [LinearMap.domRestrict_apply,LinearMap.sum_apply,LinearMap.smulRight_apply]
  apply Finset.sum_congr rfl
  intro j _
  change _ • (w j • seed.parameterNormal p.1 (a j) (integerEnergyValue z.oldRows p.2.1 j))=_
  rw [smul_smul]; congr 1; exact mul_comm _ _

theorem nativeRadiusCompression_unit (a : Par) (p : Paid) :
    Rad (fun _ => 1) a p=originalSlowCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code a p := by
  rw [native_slow_compression_eq_original_residual seed «D» raw z m ρ sf θ d ds lo hi ε δ C code]
  have hcol : nativeRadiusColumn seed (fun _ => 1) p.1 a = fun j => seed.parameterNormal p.1 (a j) := by
    funext j; ext u; simp [nativeRadiusColumn]
  unfold nativeRadiusCompression
  rw [hcol]

theorem native_radius_original_kernel {c x : M} (hx : x∈(extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c).source)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (v : Lift) (pulse : Icc lo hi) (Q : StressCoordinateModel n) :
    Q∈(nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c x,v,pulse.val)).ker ↔
      originalStressFrame b c x hx Q∈(Held (x,(fun j => (v j : Real.Angle)),pulse)).ker := by
  constructor
  · intro h
    change Holds (x,(fun j => (v j : Real.Angle)),pulse) (originalStressFrame b c x hx Q)=0
    funext j
    exact (nativeIntegerHeldChart_original b c «D» raw z m ρ θ d ds δ C code ε hr hs x hx v pulse Q j).symm.trans
      (congrArg (fun t : EuclideanSpace ℝ (Fin («D».beforePulse+1)) => t j) h)
  · intro h
    apply PiLp.ext
    intro j
    exact (nativeIntegerHeldChart_original b c «D» raw z m ρ θ d ds δ C code ε hr hs x hx v pulse Q j).trans
      (congrFun h j)

/-- Weighted coordinate rows still detect every nonzero frame vector
on precisely the same set of labels, including every original zero mask. -/
theorem native_radius_rows_detect {J : Type*} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (row : J → Module.Dual ℝ F) (w : J → ℝ) (hw : ∀ j, w j≠0)
    (detect : ∀ u : F, (∀ j, row j u=0) → u=0) :
    ∀ u : F, (∀ j, (w j • row j) u=0) → u=0 := by
  intro u hu
  apply detect u
  intro j
  exact (mul_eq_zero.mp (hu j)).resolve_left (hw j)

/-- In any actual held frame, with one scalar amplitude per label, the
cokernel equation is the fixed-slow scalar incidence for the weighted rows. -/
private theorem native_radius_frame_annihilator
    (x : M) (pulse : Icc lo hi) (v : Lift)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (a : Par) (w : OldLine n → ℝ) (l : Nrm x)
    (fr : Fin (2*n-1) → Marks → StressCoordinateModel n)
    (hfr : let y : Marks := (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) x x,v,pulse.val)
      Submodule.span ℝ (range fun i => fr i y)=(nativeIntegerHeldChart b x «D» raw z m ρ θ d ds δ C code ε y).ker)
    (hz : ∀ Q, inner ℝ l (Rad w a (x,(fun j => (v j : Real.Angle)),pulse) Q)=0)
    (u : Frame) :
    (∑ j, (w j * frameOptionalRow «D» raw z sf ds b x fr j (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) x x,v,pulse.val) u) *
        inner ℝ l (seed.parameterNormal x (a j) (integerEnergyValue z.oldRows (fun i => (v i : Real.Angle)) j)))=0 := by
  let y : Marks := (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) x x,v,pulse.val)
  let hx := mem_extChartAt_source (I := 𝓘(ℝ,CriticalEmbedding.E n)) x
  let q := ∑ i, u i • fr i y
  have hq : q∈(nativeIntegerHeldChart b x «D» raw z m ρ θ d ds δ C code ε y).ker := by
    rw [← hfr]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have hh := (native_radius_original_kernel «D» raw z m ρ θ d ds b lo hi ε δ C code hx hr hs v pulse q).mp hq
  let Q : (Held (x,(fun j => (v j : Real.Angle)),pulse)).ker := ⟨originalStressFrame b x x hx q,hh⟩
  have h := hz Q
  rw [nativeRadiusCompression_apply,inner_sum] at h
  simp only [real_inner_smul_right] at h
  have row (j : OldLine n) :
      frameOptionalRow «D» raw z sf ds b x fr j (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) x x,v,pulse.val) u =
        originalMaskedOptional «D» raw z sf ds x j Q.val :=
    frameOptionalRow_original «D» raw z sf ds b x hr fr j x hx v pulse.val u
  simpa only [row] using h

/-- Almost every normal array in the rank-three ball works at every old
angle at this slow point for these prescribed radii. -/
theorem native_radius_fixed_slow_bad_null
    (x : M) (pulse : Icc lo hi) (w : OldLine n → ℝ) (hw : ∀ j, 0<w j)
    (hn : 100≤n) (hiRef : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ j,3≤finrank ℝ (seed.deformed a j x).toLinearMap.range)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) :
    volume {p : Fin k → ℝ | coord p∈Metric.closedBall (0 : Par) r ∧
      ∃ θ' : Angles, ¬Surjective (Rad w (coord p) (x,θ',pulse))}=0 := by
  let Mark (v : Lift) : Paid := (x,(fun i => (v i : Real.Angle)),pulse)
  let Src := (Fin k → ℝ) × (Lift × Nrm x)
  let bad : Set Src := {s | coord s.1∈Metric.closedBall (0 : Par) r ∧ s.2.2≠0 ∧
    ∀ Q, inner ℝ s.2.2 (Rad w (coord s.1) (Mark s.2.1) Q)=0}
  apply measure_mono_null (t := Prod.fst '' bad)
  · rintro p ⟨hp,angles,fail⟩
    let v : Lift := fun j => (angles j).toReal
    have hv : (fun j => (v j : Real.Angle))=angles := funext fun j => Real.Angle.coe_toReal _
    have hfail : ¬Surjective (Rad w (coord p) (Mark v)) := by
      change ¬Surjective (Rad w (coord p) (x, (fun i => (v i : Real.Angle)), pulse))
      revert hv; generalize (fun i => (v i : Real.Angle)) = ang; rintro rfl; exact fail
    let T := Rad w (coord p) (Mark v)
    obtain ⟨u,hu⟩ : ∃ u : Nrm x, u∉T.range := by
      by_contra! full
      exact hfail (fun u => full u)
    let L := T.range
    let l := u-L.starProjection u
    have hl : l≠0 := fun hh => hu (L.starProjection_eq_self_iff.mp (sub_eq_zero.mp hh).symm)
    have horth : l∈Lᗮ := Submodule.sub_starProjection_mem_orthogonal (K := L) u
    exact ⟨(p,v,l),⟨hp,hl,fun Q => (L.mem_orthogonal' l).mp horth _ ⟨Q,rfl⟩⟩,rfl⟩
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume bad Prod.fst
  intro s hsBad
  obtain ⟨hp,hl,hzero⟩ := hsBad
  let slow (v : Lift) : Marks := (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) x x,v,pulse.val)
  obtain ⟨U,hU,hy,_,fr,_,ker,hrf,_,span,_,_,_⟩ :=
    frames x x (mem_extChartAt_source (I := 𝓘(ℝ,CriticalEmbedding.E n)) x) s.2.1 pulse
  let rows (j : OldLine n) (v : Lift) := frameOptionalRow «D» raw z sf ds b x fr j (slow v)
  let weights (j : OldLine n) (v : Lift) := w j • rows j v
  let O := slow ⁻¹' U
  let W := (univ : Set (Fin k → ℝ)) ×ˢ (O ×ˢ (univ : Set (Nrm x)))
  have hc : ContDiff ℝ ∞ slow := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hW : IsOpen W := isOpen_univ.prod ((hU.preimage hc.continuous).prod isOpen_univ)
  have hsW : s∈W := ⟨mem_univ _,hy,mem_univ _⟩
  let eqn := fixedSlowEquation seed x coord z.oldRows weights
  have smooth : ContDiffOn ℝ ∞ eqn W := fixedSlowEquation_smooth seed x coord z.oldRows weights O
    (fun j => (contDiffOn_const (c := w j)).smul ((hrf j).comp hc.contDiffOn (fun _ h => h)))
  have eq0 (t : Src) (ht : t∈W) (hb : t∈bad) : eqn t=0 := by
    funext i
    exact native_radius_frame_annihilator seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code x pulse t.2.1
      hr hs (coord t.1) w t.2.2 fr (ker _ ht.2.1).2 hb.2.2 (Pi.single i 1)
  have count : (31*n+9)/10 ≤ (Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  have hdet : ∀ u : Frame, (∀ j,(weights j s.2.1) u=0) → u=0 := by
    apply native_radius_rows_detect (fun j => (rows j s.2.1).toLinearMap) w (fun j => (hw j).ne')
    exact fun u h => detect_of_span (fun j => (rows j s.2.1).toLinearMap) Finset.univ
      (span _ count) u (fun j => h j.val)
  have onto := fixedSlowEquation_submersive seed x coord z.oldRows weights s
    ((smooth.contDiffAt (hW.mem_nhds hsW)).differentiableAt (by simp)) (rank _ hp) hl hdet
  have normalDim : finrank ℝ (Nrm x)=n-1 :=
    referenceHorizontalNormal_finrank (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (by simp [CriticalEmbedding.E]) x hiRef
  have dim : finrank ℝ Src < k + finrank ℝ (fderiv ℝ eqn s).toLinearMap.range := by
    rw [LinearMap.range_eq_top.mpr onto,finrank_top]
    simp only [Src,Module.finrank_prod,Module.finrank_fin_fun,normalDim]
    omega
  obtain ⟨V,hV,hsv,_,null⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
    hW smooth contDiff_fst.contDiffOn hsW (eq0 s hsW ⟨hp,hl,hzero⟩) dim
  refine ⟨V∩W,hV.inter hW,⟨hsv,hsW⟩,measure_mono_null ?_ null⟩
  rintro _ ⟨t,⟨hb,ht⟩,rfl⟩
  exact ⟨t,⟨ht.1,eq0 t ht.2 hb⟩,rfl⟩

/-- One parameter works for the entire original torus and belongs to
any prescribed positive-volume admissible region of the same raw chart. -/
theorem native_elect_radius_fixed_slow
    (x : M) (pulse : Icc lo hi) (w : OldLine n → ℝ) (hw : ∀ j, 0<w j)
    (hn : 100≤n) (hiRef : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ j,3≤finrank ℝ (seed.deformed a j x).toLinearMap.range)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)) (hP : 0<volume P)
    (hsub : ∀ p∈P, coord p∈Metric.closedBall (0 : Par) r) :
    ∃ p∈P, (∀ angles : Angles, Surjective (Rad w (coord p) (x,angles,pulse))) ∧
      ∀ j, ‖fourEnergyColumns (nativeRadiusColumn seed w x (coord p) j)‖=w j ∧
        3≤finrank ℝ (nativeRadiusColumn seed w x (coord p) j).range := by
  have hz := native_radius_fixed_slow_bad_null seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code
    x pulse w hw hn hiRef hr hs r κ rank frames coord
  obtain ⟨p,hp,works⟩ : ∃ p∈P, ∀ angles : Angles,Surjective (Rad w (coord p) (x,angles,pulse)) := by
    by_contra! h
    exact (ne_of_gt hP) (measure_mono_null
      (fun p hp => show coord p ∈ Metric.closedBall (0 : Par) r ∧
        ∃ θ' : Angles, ¬Surjective (Rad w (coord p) (x, θ', pulse)) from ⟨hsub p hp, h p hp⟩) hz)
  refine ⟨p,hp,works,?_⟩
  intro j
  rw [nativeRadiusColumn_range seed w x (coord p) j (hw j).ne']
  exact ⟨nativeRadiusColumn_frobenius seed w x (coord p) j (hw j).le,
    seed.moved_normal_rank (coord p) x j (rank _ (hsub p hp) j)⟩

/-- Countably many nominated slow points and radius lists can be tested
against one raw coefficient array. Each test quantifies over the whole torus. -/
theorem native_elect_radius_countably_many {J : Type*} [Countable J]
    (x : J → M) (pulse : J → Icc lo hi) (w : J → OldLine n → ℝ) (hw : ∀ j i, 0<w j i)
    (hn : 100≤n) (hiRef : ∀ y, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f y))
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i y,3≤finrank ℝ (seed.deformed a i y).toLinearMap.range)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)) (hP : 0<volume P)
    (hsub : ∀ p∈P, coord p∈Metric.closedBall (0 : Par) r) :
    ∃ p∈P, (∀ j (angles : Angles), Surjective (Rad (w j) (coord p) (x j,angles,pulse j))) ∧
      ∀ j i, ‖fourEnergyColumns (nativeRadiusColumn seed (w j) (x j) (coord p) i)‖=w j i ∧
        3≤finrank ℝ (nativeRadiusColumn seed (w j) (x j) (coord p) i).range := by
  let bad (j : J) : Set (Fin k → ℝ) := {p | coord p∈Metric.closedBall (0 : Par) r ∧
    ∃ angles : Angles, ¬Surjective (Rad (w j) (coord p) (x j,angles,pulse j))}
  have null (j : J) : volume (bad j)=0 :=
    native_radius_fixed_slow_bad_null seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code (x j) (pulse j)
      (w j) (hw j) hn (hiRef _) hr hs r κ (fun a ha i => rank a ha i (x j)) frames coord
  have witness : ∃ p∈P, p∉⋃ j,bad j := by
    by_contra! all
    exact (ne_of_gt hP) (measure_mono_null (fun p hp => all p hp) (measure_iUnion_null null))
  obtain ⟨p,hp,hgood⟩ := witness
  refine ⟨p,hp,?_,?_⟩
  · intro j angles
    by_contra fail
    exact hgood (mem_iUnion.mpr ⟨j,hsub p hp,angles,fail⟩)
  · intro j i
    rw [nativeRadiusColumn_range seed (w j) (x j) (coord p) i (hw j i).ne']
    exact ⟨nativeRadiusColumn_frobenius seed (w j) (x j) (coord p) i (hw j i).le,
      seed.moved_normal_rank (coord p) (x j) i (rank _ (hsub p hp) i (x j))⟩

/-- Smoothness of the selected prescribed columns in both slow
coordinates. The angular coefficients above are restrictions of this field. -/
private theorem contMDiff_slice_left_rows {E H M P F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : P × M → F} (hg : ContMDiff ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, F) ∞ g) (a : P) :
    ContMDiff I 𝓘(ℝ, F) ∞ (fun x => g (a, x)) :=
  hg.comp (contMDiff_const.prodMk contMDiff_id)

theorem native_radius_ambient_field
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (w : OldLine n → M × ℝ → ℝ)
    (hw : ∀ j, ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (w j)) (a : Par) (i : OldLine n) :
    ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,FourEnergy →L[ℝ] ReferenceAmbient n) ∞
      (fun y : M × ℝ => w i y • seed.deformed a i y.1) := by
  have coeff : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,FourEnergy →L[ℝ] ReferenceAmbient n) ∞ (seed.deformed a i) :=
    contMDiff_slice_left_rows (seed.deformed_smooth hf hiRef i) a
  exact (hw i).smul (coeff.comp contMDiff_fst)

/-- The actual selected native window pays the rank neighborhood, held
frame, original erasure and smooth measuring solution before any slow sample
or label radii are specified. All nominated tests can use an arbitrarily
small common raw normal parameter. -/
theorem native_basic_window_prescribed_slow_samples
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (hr : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (d i))
    (paid : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ e > (0 : ℝ), ∀ ε∈Ioc 0 e,
      ∀ {J : Type*} [Countable J] (y : J → Slab) (w : J → OldLine n → ℝ),
        (∀ j i,0<w j i) → ∀ rad>0, ∃ a : Par, ‖a‖<rad ∧
          (∀ j (angles : Angles), Surjective
            (nativeRadiusCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code (w j) a
              ((y j).1,angles,(y j).2))) ∧
          ∀ j i, ‖fourEnergyColumns (nativeRadiusColumn seed (w j) (y j).1 a i)‖=w j i ∧
            3≤finrank ℝ (nativeRadiusColumn seed (w j) (y j).1 a i).range := by
  have dim : finrank ℝ (CriticalEmbedding.E n)=n := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  obtain ⟨seed⟩ := exists_unitReferenceSeed (by omega : 11≤n) dim f hf hiRef
  obtain ⟨r,hpos,rank⟩ := seed.rank_neighborhood hf hiRef
  obtain ⟨κ,_,geometry⟩ := NativeBasicRankWindow.mainline «D» hn raw hr z m ρ sf θ d ds b g lo hi δ C code
    hsf hds hd paid
  obtain ⟨_,_,e,_,he,_,_,_,_,_,solve,works⟩ := geometry
  refine ⟨seed,e,he,?_⟩
  intro ε hε J _ y w hw rad hrad
  have bound : |ε|≤e := by simpa only [abs_of_pos hε.1] using hε.2
  let coord := originalSprayRawDecode (OldLine n) (2*n-1)
  let t := min r rad
  let P := coord ⁻¹' Metric.ball (0 : Par) t
  have ht : 0<t := lt_min hpos hrad
  have hP : 0<volume P := (Metric.isOpen_ball.preimage coord.continuous).measure_pos volume
    ⟨0,by change coord 0∈Metric.ball (0 : Par) t; rw [map_zero]; exact Metric.mem_ball_self ht⟩
  have small (p) (hp : p∈P) : ‖coord p‖<t := by
    have hp' : coord p ∈ Metric.ball (0 : Par) t := hp
    simpa only [Metric.mem_ball,dist_zero_right] using hp'
  have ball (p) (hp : p∈P) : coord p∈Metric.closedBall (0 : Par) r := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (small p hp).le.trans (min_le_left _ _)
  obtain ⟨p,hp,onto,energy⟩ := native_elect_radius_countably_many seed «D» raw z m ρ sf θ d ds b g lo hi
    ε δ C code (fun j => (y j).1) (fun j => (y j).2) w hw hn hiRef hr (solve ε bound).1
    r κ rank (works ε hε).2.2.1 coord P hP ball
  exact ⟨coord p,(small p hp).trans_le (min_le_right _ _),onto,energy⟩

end Coefficients

end CriticalEmbedding.SignedPencils.P03
