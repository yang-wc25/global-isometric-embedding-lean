import CriticalEmbedding.Coefficients.NativeRadialSamplingSource
import CriticalEmbedding.Coefficients.NativeRadialGaussianParameters
import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial

/-!
# Readings of the original physical Haar room

The original angular field, its material support and the selected Haar room
are retained together. Radial Gaussian and physical tensor readings use one
coordinate change, before a sampled scale or spatial point is chosen.
These data and their polynomial bounds do not depend on the later purchase.
-/

noncomputable section

open Set Function MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Endpoint Endpoint.GaussianPrimary

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}

local notation "Model" => CriticalEmbedding.E n

/-- Retain the original phase chart, complex Hessian, both ground polarizations
and the translated angular support which produced one physical Haar column. -/
structure MaterialHaarField (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
    (eb : Basis (Fin n) ℝ Model) (k : ℕ) (body : Set (NativeMarkSource 96 k))
    (O : Set Model) (r : ℝ) (mark : Model→body→MeanAngularMark n) where
  anchor : Model × NativeMarkSource 96 k
  frequency : Model × NativeMarkSource 96 k → StrongDual ℝ Model
  angular : NativeAngularField N eb (fderiv ℝ N.row) frequency anchor
  offset : Model→NativeMarkSource 96 k
  offsetSmooth : ContDiffOn ℝ ∞ offset O
  inside : ∀ z∈O,∀ t : body,(z,offset z+r • t.val)∈angular.guard
  realizes : ∀ z∈O,∀ t : body,let p := (z,offset z+r • t.val)
    mark z t=N.complexColumnMark z (frequency p) (angular.right p 0) (angular.right p 1) (angular.gaussianMass p)

/-- Read the two Hessian forms and both ground vectors before angular integration. -/
def MaterialHaarField.gaussianParameters {eb : Basis (Fin n) ℝ Model} {k:ℕ}
    {B₀:Set (NativeMarkSource 96 k)} {O:Set Model} {radius:ℝ} {mark:Model→B₀→MeanAngularMark n}
    {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    (shader:MaterialHaarField N eb k B₀ O radius mark) (z:Model) (shift:NativeMarkSource 96 k) :=
  let p:=(z,shader.offset z+shift)
  let coord:=EuclideanSpace.equiv (Fin n) ℝ
  (shader.frequency p,(markHessianForm (shader.angular.hessian p) coord Complex.imCLM,
    (markHessianForm (shader.angular.hessian p) coord Complex.reCLM,
      (shader.angular.realGround 0 p,shader.angular.realGround 1 p))))


/-- The ordinary spectral ratio uses the two actual kernel frames of the field. -/
def MaterialHaarField.ratioAtShift {eb:Basis (Fin n) ℝ Model} {k:ℕ}
    {B₀:Set (NativeMarkSource 96 k)} {O:Set Model} {radius:ℝ} {mark:Model→B₀→MeanAngularMark n}
    {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    (field:MaterialHaarField N eb k B₀ O radius mark) (z:Model) (shift:NativeMarkSource 96 k) : ℝ :=
  let p:=(z,field.offset z+shift)
  nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
    (field.frequency p) (field.angular.right p) (field.angular.left p) (field.angular.hessian p)

def MaterialHaarField.physicalPairAtShift {eb:Basis (Fin n) ℝ Model} {k:ℕ}
    {B₀:Set (NativeMarkSource 96 k)} {O:Set Model} {radius:ℝ} {mark:Model→B₀→MeanAngularMark n}
    {N:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    (field:MaterialHaarField N eb k B₀ O radius mark) (z:Model) (shift:NativeMarkSource 96 k) :=
  let p:=(z,field.offset z+shift)
  (nativePhysicalPair N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
    (field.frequency p) (field.angular.right p) (field.angular.left p),field.angular.hessian p)

/-- A common domain of whole covector columns from actual selected Haar sheets. -/
structure MaterialHaarRoom {H : Type*} (μ : H → ∀ k,Measure (NativeMarkSource 96 k))
    (body : H → ∀ k,Set (NativeMarkSource 96 k)) (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
    (y : Model) where
  count : ℕ
  positiveCount : 0<count
  sheet : Fin count→H
  arity : Fin count→ℕ
  mark : ∀ j,Model→body (sheet j) (arity j)→MeanAngularMark n
  graph : KernelAtlasChart N.row (N.row y).ker y
  coordinates : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E n
  window : Set Model
  openWindow : IsOpen window
  atCenter : y∈window
  basis : Basis (Fin n) ℝ Model
  samplingRadius : ℝ
  radius_pos : 0<samplingRadius
  original : ∀ j,MaterialHaarField N basis (arity j) (body (sheet j) (arity j))
    window samplingRadius (mark j)
  inGraph : window⊆graph.domain
  inDomain : window⊆N.domain
  mass : ∀ j,0<compactMaterialHaar (body (sheet j) (arity j)) (μ (sheet j) (arity j)) univ
  integrable : ∀ z∈window,∀ j,Integrable (fun t => N.primaryIntegrand z (mark j z t))
    (compactMaterialHaar (body (sheet j) (arity j)) (μ (sheet j) (arity j)))
  regular : ∀ j,ContDiffOn ℝ ∞ (fun z => N.primaryColumn z
    (compactMaterialHaar (body (sheet j) (arity j)) (μ (sheet j) (arity j))) (mark j z)) window

section ReadMaterialRoom

variable {H : Type*} {μ : H → ∀ k,Measure (NativeMarkSource 96 k)}
  {body : H → ∀ k,Set (NativeMarkSource 96 k)} {y : Model}
  {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
  (P : MaterialHaarRoom μ body N y)

def MaterialHaarRoom.sheetLaw (j : Fin P.count) :=
  compactMaterialHaar (body (P.sheet j) (P.arity j)) (μ (P.sheet j) (P.arity j))

/-- The normalized first-election coordinates for a radial room. All
frequencies, both real Hessian forms, and both actual ground vectors
are recovered jointly on every positive-radius coordinate, before
choosing a position or taking its derivatives. -/
def MaterialHaarRoom.RadialGaussianReadings
    {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    (P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y')
    (labels:Fin P.count≃Fin P'.count) : Prop :=
  ∀j:Fin P.count,∃change:NativeMarkSource 96 (P.arity j+1)≃ₗᵢ[ℝ]NativeMarkSource 96 (P'.arity (labels j)),
    (∀θ:nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j)),
      change.symm θ.val∈nativeRadialBody (body (P.sheet j) (P.arity j))) ∧
    ∀z:Model,∀shift:NativeMarkSource 96 (P'.arity (labels j)),
      let plane:=nativeRadialSourceSplit (P.arity j) (change.symm shift)
      let α:=1+P.samplingRadius/2+plane.2
      0<α→(P'.original (labels j)).gaussianParameters z shift=
        radialGaussianParameters n α ((P.original j).gaussianParameters z plane.1) ∧
        let oldPair:=(P.original j).physicalPairAtShift z plane.1
        (P'.original (labels j)).physicalPairAtShift z shift=((oldPair.1.1,α • oldPair.1.2),α • oldPair.2)

theorem MaterialHaarRoom.RadialGaussianReadings.gaussian
    {P:MaterialHaarRoom μ body N y} {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels) :
  ∀j:Fin P.count,∃change:NativeMarkSource 96 (P.arity j+1)≃ₗᵢ[ℝ]NativeMarkSource 96 (P'.arity (labels j)),
    (∀θ:nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j)),
      change.symm θ.val∈nativeRadialBody (body (P.sheet j) (P.arity j))) ∧
    ∀z:Model,∀shift:NativeMarkSource 96 (P'.arity (labels j)),
      let plane:=nativeRadialSourceSplit (P.arity j) (change.symm shift)
      let α:=1+P.samplingRadius/2+plane.2
      0<α→(P'.original (labels j)).gaussianParameters z shift=
        radialGaussianParameters n α ((P.original j).gaussianParameters z plane.1) := by
  intro j
  obtain ⟨change,bodyMap,formula⟩:=same j
  exact ⟨change,bodyMap,fun z shift h=>(formula z shift h).1⟩

/-- On the actual radial body, every contracted angular sample pays the
positivity condition in the full reading. One coordinate change is chosen
before the sample, contraction and spatial point, and it recovers both
the Gaussian parameters and the physical pair together. -/
theorem MaterialHaarRoom.RadialGaussianReadings.at_sampled_scale
    {P:MaterialHaarRoom μ body N y} {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels) :
    ∀ j:Fin P.count,
      ∃ change:NativeMarkSource 96 (P.arity j+1)≃ₗᵢ[ℝ]NativeMarkSource 96 (P'.arity (labels j)),
        ∀ θ:nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j)),
          let plane:=nativeRadialSourceSplit (P.arity j) (change.symm θ.val)
          plane.1∈body (P.sheet j) (P.arity j) ∧
          ∀ s∈Icc 0 P.samplingRadius,
            let α:=1+P.samplingRadius/2+s*plane.2
            α∈Icc 1 (1+P.samplingRadius) ∧
            ∀ z:Model,
              (P'.original (labels j)).gaussianParameters z (s • θ.val)=
                radialGaussianParameters n α ((P.original j).gaussianParameters z (s • plane.1)) ∧
              let oldPair:=(P.original j).physicalPairAtShift z (s • plane.1)
              (P'.original (labels j)).physicalPairAtShift z (s • θ.val)=
                ((oldPair.1.1,α • oldPair.1.2),α • oldPair.2) := by
  intro j
  obtain ⟨change,bodyMap,formula⟩:=same j
  refine ⟨change,?_⟩
  intro θ plane
  refine ⟨(bodyMap θ).1,?_⟩
  intro s hs α
  have range:α∈Icc 1 (1+P.samplingRadius):=
    radial_sampled_factor_mem_Icc hs (bodyMap θ).2
  refine ⟨range,?_⟩
  intro z
  have gate : 0<1+P.samplingRadius/2+
      (nativeRadialSourceSplit (P.arity j) (change.symm (s • θ.val))).2 := by
    have positive:0<α:=zero_lt_one.trans_le range.1
    simpa only [α,plane,map_smul,Prod.smul_snd,smul_eq_mul] using positive
  simpa only [α,plane,map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using
    formula z (s • θ.val) gate

#print axioms MaterialHaarRoom.RadialGaussianReadings.at_sampled_scale

/-- The actual polynomial mark on one elected sheet, with a scalar cutoff
applied to the frequency, the two quadratic forms and the two ground vectors.
The width and the constant material weight have their original values. -/
def MaterialHaarRoom.sheetPolynomial (j : Fin P.count) (gain : ℝ)
    (p : Model × NativeMarkSource 96 (P.arity j)) (d : ℝ) :
    PolynomialMark (Fin 1) n (criticalDim n) :=
  let sheet := P.original j
  let coord := EuclideanSpace.equiv (Fin n) ℝ
  ⟨d,1,gain • sheet.frequency p,
    gain • markHessianForm (sheet.angular.hessian p) coord Complex.imCLM,
    gain • markHessianForm (sheet.angular.hessian p) coord Complex.reCLM,
    fun _ => gain • sheet.angular.realGround 0 p,fun _ => gain • sheet.angular.realGround 1 p⟩

/-- The polynomial delivered to the plan reads this very shader at the
translated angle. The width coordinate is independent of its Gaussian data. -/
theorem MaterialHaarRoom.sheetPolynomial_parameters (j:Fin P.count) (z:Model)
    (shift:NativeMarkSource 96 (P.arity j)) (d:ℝ) :
    let mark:=P.sheetPolynomial j 1 (z,(P.original j).offset z+shift) d
    (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))=
      (P.original j).gaussianParameters z shift := by
  simp only [MaterialHaarRoom.sheetPolynomial,MaterialHaarField.gaussianParameters,one_smul]

/-- Bounds on the uncut polynomials of the chosen room, including the
actual angular support and the original map from angular increments to fields. -/
def MaterialHaarRoom.PolynomialGaussianBounds (radius «λ» value:ℝ) : Prop :=
  ∀ z∈P.window,∀ j:Fin P.count,∀ scale∈Icc 0 radius,∀ θ:body (P.sheet j) (P.arity j),∀ d:ℝ,
    let mark:=P.sheetPolynomial j 1 (z,(P.original j).offset z+scale • θ.val) d
    (∀ u:Model,«λ»*‖u‖^2≤mark.damping u u) ∧
      ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤value

/-- The selected radial Gaussian room retains the old positive damping
at every sampled offset. The zeroth parameter bound is paid before any
later amplitude or grade is specified. -/
theorem MaterialHaarRoom.RadialGaussianReadings.polynomial_bounds
    {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels)
    (window:P'.window=P.window) {radius damp value:ℝ} (cap:0<P.samplingRadius)
    (below:P.samplingRadius≤radius) (dpos:0≤damp)
    (paid:P.PolynomialGaussianBounds P.samplingRadius damp value) :
    P'.PolynomialGaussianBounds P.samplingRadius damp (((1+radius)+(1+radius)^n)*value) := by
  intro z hz label s hs θ d
  obtain ⟨l,rfl⟩:=labels.surjective label
  obtain ⟨change,sampled⟩:=same.at_sampled_scale l
  let read:=nativeRadialSourceSplit (P.arity l) (change.symm θ.val)
  let old:(body (P.sheet l) (P.arity l)):=⟨read.1,(sampled θ).1⟩
  let α:=1+P.samplingRadius/2+s*read.2
  obtain ⟨radialRange,readings⟩:=(sampled θ).2 s hs
  have range:α∈Icc 1 (1+radius) :=
    ⟨radialRange.1,radialRange.2.trans (add_le_add le_rfl below)⟩
  let tuple := (P.original l).gaussianParameters z (s • old.val)
  have eq : (P'.original (labels l)).gaussianParameters z (s • θ.val)=
      radialGaussianParameters n α tuple := (readings z).1
  have oldPaid:=paid z (window ▸ hz) l s hs old d
  have tupleEq:=P.sheetPolynomial_parameters l z (s • old.val) d
  have paid₀ : ‖tuple‖≤value := tupleEq ▸ oldPaid.2
  have freshEq:=(P'.sheetPolynomial_parameters (labels l) z (s • θ.val) d).trans eq
  constructor
  · intro u
    have damping:=congrArg (fun v:RadialGaussianTuple n=>v.2.1 u u) freshEq
    rw [damping]
    have oldDamp:=congrArg (fun v:RadialGaussianTuple n=>v.2.1 u u) tupleEq
    have hpaid:=oldPaid.1 u
    rw [oldDamp] at hpaid
    change damp*‖u‖^2≤α*(tuple.2.1 u u)
    exact hpaid.trans (le_mul_of_one_le_left (le_trans (mul_nonneg dpos (sq_nonneg _)) hpaid) range.1)
  · rw [freshEq]
    exact radialGaussianParameters_norm_le (cap.le.trans below) range tuple paid₀

#print axioms MaterialHaarRoom.RadialGaussianReadings.gaussian
#print axioms MaterialHaarRoom.sheetPolynomial_parameters
#print axioms MaterialHaarRoom.RadialGaussianReadings.polynomial_bounds

end ReadMaterialRoom

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
