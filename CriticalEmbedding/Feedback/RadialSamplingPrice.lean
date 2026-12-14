import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Feedback.PhysicalSamplingPrice

/-! The original augmented radial sampler, with the actual normalized
product Haar law and the complete positive polynomial rule. -/

noncomputable section
open Set Function Metric Filter MeasureTheory Module Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped Classical ContDiff Topology BigOperators NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.SignedPencils.P04
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Reserve the last ordinary free coordinate for an independent radial
draw. The rectangular pivot coordinates stay in the original sheet. -/
def nativeRadialSourceSplit (k : ℕ) :
    NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p.1,fun i => p.2 i.succ),p.2 0)
      invFun := fun p => (p.1.1,Fin.cons p.2 p.1.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by
        refine Prod.ext rfl ?_
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨w,t⟩,s⟩
        rfl }

def nativeRadialInterval : Set ℝ := Icc (-(1/2:ℝ)) (1/2:ℝ)

theorem nativeRadialInterval_mass : (volume : Measure ℝ) nativeRadialInterval = 1 := by
  norm_num [nativeRadialInterval,Real.volume_Icc]

def nativeRadialBody {k : ℕ} (K : Set (NativeMarkSource 96 k)) : Set (NativeMarkSource 96 (k+1)) :=
  nativeRadialSourceSplit k ⁻¹' (K ×ˢ nativeRadialInterval)

def nativeRadialLaw {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) : Measure (NativeMarkSource 96 (k+1)) :=
  (μ.prod (volume : Measure ℝ)).map (nativeRadialSourceSplit k).symm

theorem nativeRadialLaw_haar {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure] :
    (nativeRadialLaw μ).IsAddHaarMeasure := by unfold nativeRadialLaw; infer_instance

theorem nativeRadialBody_compact {k : ℕ} {K : Set (NativeMarkSource 96 k)} (hK : IsCompact K) :
    IsCompact (nativeRadialBody K) := by
  exact (nativeRadialSourceSplit k).toHomeomorph.isCompact_preimage.mpr (hK.prod isCompact_Icc)

/-- This is the actual angular-radial support of the first purchased
sheets, in their augmented native coordinates. -/
abbrev radialMomentBody {k : ℕ} (arity : Fin k → ℕ) :=
  Set.univ.pi (fun j => nativeRadialBody (nativeSamplingUnitBall (arity j)))

abbrev radialMomentAmbient {k : ℕ} (arity : Fin k → ℕ) :=
  (j : Fin k) → NativeMarkSource 96 (arity j+1)

def radialMomentHaar {k : ℕ} (arity : Fin k → ℕ) : Measure (radialMomentBody arity) :=
  compactMaterialHaar (radialMomentBody arity)
    (Measure.pi (fun j => nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j)))))

abbrev radialMomentCoordinate {k : ℕ} (arity : Fin k → ℕ) (t : radialMomentBody arity) :=
  (Module.finBasis ℝ (radialMomentAmbient arity)).equivFun t.val

abbrev radialMomentRows {k : ℕ} (arity : Fin k → ℕ) (degree : ℕ) :=
  polynomialMoments (polynomialMomentExponent (σ:=Fin (finrank ℝ (radialMomentAmbient arity))) degree)
    (radialMomentCoordinate arity)

theorem radial_moment_body_geometry {k : ℕ} (arity : Fin k → ℕ) :
    IsCompact (radialMomentBody arity) ∧ Convex ℝ (radialMomentBody arity) ∧
    (0 : radialMomentAmbient arity)∈interior (radialMomentBody arity) := by
  refine ⟨isCompact_univ_pi (fun j => nativeRadialBody_compact (nativeSamplingUnitBall_compact _)),
    convex_pi (fun j _ => ((convex_closedBall (0 : NativeMarkSource 96 (arity j)) 1).prod
      (convex_Icc (-(1/2:ℝ)) (1/2:ℝ))).linear_preimage (nativeRadialSourceSplit (arity j)).toLinearMap),?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have sheet (j : Fin k) : ∀ᶠ t : radialMomentAmbient arity in 𝓝 0,
      t j∈nativeRadialBody (nativeSamplingUnitBall (arity j)) := by
    let f := fun t : radialMomentAmbient arity => nativeRadialSourceSplit (arity j) (t j)
    have cont : Continuous f := (nativeRadialSourceSplit _).continuous.comp (continuous_apply j)
    have op := (isOpen_ball (x:=(0:NativeMarkSource 96 (arity j))) (ε:=1)).prod
      (isOpen_Ioo (a:=(-(1/2:ℝ))) (b:=(1/2:ℝ)))
    have zero : f 0∈ball (0:NativeMarkSource 96 (arity j)) 1 ×ˢ Ioo (-(1/2:ℝ)) (1/2:ℝ) := by
      simp [f]
    filter_upwards [cont.continuousAt.eventually (op.mem_nhds zero)] with t h
    exact ⟨ball_subset_closedBall h.1,le_of_lt h.2.1,le_of_lt h.2.2⟩
  exact (Filter.eventually_all.mpr sheet).mono fun t h j _ => h j

theorem nativeMark_volume_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  simp only [Measure.volume_eq_prod]
  infer_instance

theorem radial_moment_open_pos {k : ℕ} (arity : Fin k → ℕ) :
    (radialMomentHaar arity).IsOpenPosMeasure := by
  let K := radialMomentBody arity
  let V := radialMomentAmbient arity
  let law := fun j : Fin k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j)))
  letI (j : Fin k) := nativeMark_volume_haar (arity j)
  letI (j : Fin k) : (law j).IsAddHaarMeasure := nativeRadialLaw_haar (k:=arity j)
    (volume : Measure (NativeMarkSource 96 (arity j)))
  obtain ⟨compact,convex,atZero⟩ := radial_moment_body_geometry arity
  have dense : closure (interior K)=K :=
    (convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,atZero⟩).trans compact.isClosed.closure_eq
  refine ⟨?_⟩
  intro U opened occupied
  obtain ⟨W,op,rfl⟩ := isOpen_induced_iff.mp opened
  obtain ⟨x,hx⟩ := occupied
  have limit : x.val∈closure (interior K) := dense.symm ▸ x.property
  have intersects := (_root_.mem_closure_iff.mp limit) W op hx
  have mass := (op.inter isOpen_interior).measure_pos (Measure.pi law) intersects
  have push := congrArg (fun ν : Measure V => ν W) (compactMaterialHaar_spec K (Measure.pi law) compact).2
  rw [Measure.map_apply measurable_subtype_coe op.measurableSet,Measure.restrict_apply op.measurableSet] at push
  change compactMaterialHaar K (Measure.pi law) (Subtype.val ⁻¹' W) ≠ 0
  rw [push]
  have sub : W ∩ interior K ⊆ W ∩ K := fun _ h => ⟨h.1,interior_subset h.2⟩
  exact (mass.trans_le (measure_mono sub)).ne'

/-- A fixed exact rule for the true enlarged measure. Each selected point
is the joint direction and radial coordinate that entered its own plan. -/
structure RadialFixedMomentPacket {k : ℕ} (arity : Fin k→ℕ) (degree slots : ℕ) where
  rule : PositiveMomentRule (samplingProbability (radialMomentHaar arity)) (radialMomentRows arity degree) slots
  full : Surjective (fun a : Fin slots→ℝ => (∑i,a i,∑i,a i • radialMomentRows arity degree (rule.node i)))
  exact_polynomial : ∀p : MvPolynomial (Fin (finrank ℝ (radialMomentAmbient arity))) ℝ,p.totalDegree≤degree →
    (∑i,((radialMomentHaar arity).real univ*rule.weight i)*MvPolynomial.eval (radialMomentCoordinate arity (rule.node i)) p)=
      ∫ θ,MvPolynomial.eval (radialMomentCoordinate arity θ) p ∂(radialMomentHaar arity)
  positive : 0<(radialMomentHaar arity).real univ

theorem radial_sampling_probability {k : ℕ} (arity : Fin k → ℕ) :
    IsProbabilityMeasure (samplingProbability (radialMomentHaar arity)) := by
  let K := radialMomentBody arity
  let μ := radialMomentHaar arity
  let laws := fun j : Fin k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j)))
  letI (j : Fin k) := nativeMark_volume_haar (arity j)
  letI (j : Fin k) : (laws j).IsAddHaarMeasure := nativeRadialLaw_haar (k:=arity j)
    (volume : Measure (NativeMarkSource 96 (arity j)))
  obtain ⟨compact,_,zero⟩ := radial_moment_body_geometry arity
  letI : Nonempty K := ⟨⟨0,interior_subset zero⟩⟩
  letI : IsFiniteMeasure μ := (compactMaterialHaar_spec K (Measure.pi laws) compact).1
  letI : μ.IsOpenPosMeasure := radial_moment_open_pos arity
  exact samplingProbability_univ μ (isOpen_univ.measure_ne_zero μ univ_nonempty)

theorem radial_moment_coordinates_continuous {k : ℕ} (arity : Fin k → ℕ) :
    Continuous (radialMomentCoordinate arity) :=
  (Module.finBasis ℝ (radialMomentAmbient arity)).equivFun.toLinearMap.continuous_of_finiteDimensional.comp
    continuous_subtype_val

#print axioms nativeMark_volume_haar
#print axioms nativeRadialInterval_mass
#print axioms nativeRadialLaw_haar
#print axioms nativeRadialBody_compact
#print axioms radial_moment_body_geometry
#print axioms radial_moment_open_pos
#print axioms radial_sampling_probability
#print axioms radial_moment_coordinates_continuous

section PaidSampling
open CriticalEmbedding.Installation
variable {n stage k : ℕ} {B : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- The actual fixed packet, including its own rule on each occupied site.
The material depth and the selected angular degree pay all differentiation
orders without a further degree hypothesis. -/
theorem radial_sampled_freezing (arity : Fin k → ℕ) (a : EuclideanSpace ℝ (Fin (finrank ℝ (radialMomentAmbient arity)))) (cap : ℝ)
    (c : ℝ) (hc : 0 < c) (par : PhysicalFeedbackParameters n stage)
    (P J q : ℕ) (high : (9/8:ℝ) < par.β*((q:ℝ)+1))
    {trunc material : ℕ} (positive : 0 < trunc)
    (rows : registeredIntegralDepth n q J trunc + 1 ≤ material)
    (elected : registeredIterateDegree par material 0 ≤ P)
    (M U T radius : ℝ) (hM : 0 ≤ M) (hu : 0 ≤ U) (ht : 0 ≤ T) (nr : 0 ≤ radius) :
    let μ := samplingProbability (radialMomentHaar arity)
    let coords := radialMomentCoordinate arity
    let e := blockExponent stage
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
      ∀ (r d v w : Pos), (r:ℝ) = (d:ℝ) * h^par.β →
        (d:ℝ) = Real.sqrt (h^(e+2*par.β)) →
        (v:ℝ) = Real.sqrt (h^e) → (w:ℝ) = 33*h^(e/2-e/640)/128 →
      ∀ ρ ∈ Icc (0:ℝ) cap, ρ ≤ radius*h^par.β →
      let key := fun θ => a+ρ • angularVector coords θ
      ∀ (χ W : X → ℝ), ContDiff ℝ ∞ χ → ∀ compact : HasCompactSupport χ,
        WeightedJetBound material w univ χ T → ContDiff ℝ ∞ W → WeightedJetBound material w univ W U →
      ∀ (F : ((EuclideanSpace ℝ (Fin (finrank ℝ (radialMomentAmbient arity))) × X) × X) → B), ContDiff ℝ ∞ F →
        (∀ p ∈ contractedAngularBody coords a cap, ∀ z ∈ tsupport χ, ∀ y, ∀ k ≤ J,
          ‖iteratedFDeriv ℝ (P+1) (fun u => angularSiteJet F k ((u,z),y)) p‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
        (∀ θ z, (w:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ material,
          ‖iteratedFDeriv ℝ k (fun p : X × X => F ((key θ,(w:ℝ) • p.1),p.2)) (z,y)‖ ≤
            M * Real.exp (-c*‖y‖^2)) →
      ∀ j : ℕ, (j = 0 → ∀ z ∈ tsupport χ, ∀ y : X,
        angularIntegral μ key F (z,-y) = angularIntegral μ key F (z,y)) →
      let S := physicalLatticeSites (tsupport χ) compact r
      ∀ L : ℕ, ∀ rules : ↥S → RadialFixedMomentPacket arity P L,
      let R := fun i => (rules i).rule
      let live := angularSiteSample S r d R key χ F
      let frozen := angularSiteSample S r d R key (fun z => W z * χ z) F
      ForcingJet J v univ univ ((d:ℝ)^j • (fun z => W z • live z - frozen z))
        (2 * h^(e/640)) := by
  intro μ coords e
  letI : CompactSpace (radialMomentBody arity) :=
    isCompact_iff_compactSpace.mp (radial_moment_body_geometry arity).1
  letI : IsProbabilityMeasure μ := radial_sampling_probability arity
  obtain ⟨order,enough⟩ := registered_freezing_orders par positive rows elected
  obtain ⟨entry,price⟩ := uniform_sampled_freezing (B:=B)
    μ coords (radial_moment_coordinates_continuous arity) a cap c hc par
    P J q high enough M U T radius hM hu ht nr
  refine ⟨entry,?_⟩
  intro h hp small r d v w spacing fd fv fw ρ hr shrink key χ W sc compact wc sw ww F sf
    angularRows centreRows j parity S L rules R live frozen
  exact price h hp small r d v w spacing fd fv fw ρ hr shrink χ W sc compact
    ⟨wc.1,fun i hi => wc.2 i (hi.trans order)⟩ sw
    ⟨ww.1,fun i hi => ww.2 i (hi.trans order)⟩ F sf angularRows
    (fun θ z hz y i hi => centreRows θ z hz y i (hi.trans order)) j parity L R

#print axioms radial_sampled_freezing
end PaidSampling

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
