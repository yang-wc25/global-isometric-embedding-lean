import CriticalEmbedding.Coefficients.NativeGaussianInstalledBlocks

/-! The separating Whitney immersion, the reserved metric, the horizontal
reference and the installed Gaussian block program for one prescribed
metric. The coordinate readout of every initial critical graph is the
same specified height, independently of the horizontal response. -/

noncomputable section

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference Endpoint Convergence Convergence.Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Amb" => ReferenceAmbient n
local notation "Target" => CriticalEmbedding.E (criticalDim n)

/-- Select the actual separating height, retaining its differential
and the contraction onto its vertical coordinates. For a horizontal
reference realizing the reserve, the signed Gaussian point starts the
physical iteration on every chosen family of buffered blocks. -/
theorem original_metric_gaussian_installation
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
          ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
            (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
            ∀ {ι : Type*} [Fintype ι] {atlas : BufferedScalarAtlas ι n M} (B : PhysicalTransferBlocks atlas),
              GaussianInstalledMaterialData P inj g U Nmin g₀ h₇ height s dist cb db f hh B := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist IM x y).toReal
  obtain ⟨b₀,smooth,embed,injb⟩ := heightExists_of_compact (n:=n) (M:=M)
  let J := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let height := J ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height := J.toContinuousLinearMap.contMDiff.comp smooth
  have inject : Injective height := J.injective.comp embed.injective
  have immersion (x : M) : Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x) :=
    injective_mfderiv_linear_isometry J (smooth.mdifferentiableAt (by simp)) (injb x)
  obtain ⟨s,hs,g₀,reserved,half⟩ := exists_reserved_height_metric g height hh
  obtain ⟨c,d,hcd⟩ := exists_heightMargins_of_injective_immersion g height (hh.of_le (by simp)) inject immersion
  have margins : Draft.heightMargins (fun x => s • height x) dist (s*c) (s*d) := by
    simpa only [LinearIsometry.id_apply] using
      heightMargins_scaled_isometry hcd hs (LinearIsometry.id : CriticalEmbedding.E Q →ₗᵢ[ℝ] CriticalEmbedding.E Q)
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,s*c,s*d,reserved,half,margins,
    criticalHeightReadout_norm_le n h₇,fun u => funext (criticalHeightReadout_graph h₇ u height s),?_⟩
  intro f exactGram approximation
  obtain ⟨P,a,positive,small,smoothP,injP,near,der,four,buy⟩ :=
    four_directions_on_smooth_horizontal_reference ((le_max_left _ _).trans hn) g₀ g f exactGram approximation U hU Nmin
  have response := original_metric_graph_response g₀ g h₇ height s hh hs inject reserved half dist
    (s*c) (s*d) margins f P buy
  have initial := FourDirectionPulseData.responding_material (g:=g) (g₀:=g₀) (h₇:=h₇)
    (height:=height) (s:=s) (dist:=dist) (cb:=s*c) (db:=s*d) (lim:=f) smoothP four response
  have gaussian := RespondingMaterialData.gaussian_material (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height)
    (s:=s) (dist:=dist) (cb:=s*c) (db:=s*d) (lim:=f) ((le_max_right _ _).trans hn) smoothP initial
  refine ⟨P,a,positive,small,smoothP,injP,near,der,?_⟩
  intro ι inst atlas B
  exact GaussianGraphMaterialData.to_installed_blocks (hh:=hh) (blocks:=B) smoothP gaussian

#print axioms original_metric_gaussian_installation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
