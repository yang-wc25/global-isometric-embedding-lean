import CriticalEmbedding.Installation.NativeShapePhysicalization
noncomputable section
open Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Installation CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Installation.NativeShapeJetIdentity CriticalEmbedding.Installation.NativeShapePhysicalization
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- The native displacement has a nonzero zeroth mode. Centering removes
-- it exactly, while preserving all of the linear part.
example (F : D → V) (Z : D →L[ℝ] V) (b : V) (y : D) (s : {r:ℝ // 0<r}) (μ : ℝ) :
    nativePosition (physicalUpdate F (fun x => b+Z x) 0 s μ) 0 s y = nativePosition F 0 s y+μ • Z y := by
  rw [recenter_physicalUpdate]
  simp [smul_add]
  abel

-- On the Euclidean manifold the physical update really defines the
-- smooth global map g. Its identity chart supplies the specified germ.
example (F Z : D → V) (hF : ContDiff ℝ ∞ F) (hZ : ContDiff ℝ ∞ Z)
    (s : {r:ℝ // 0<r}) (L : ℝ) (hL : 0<L) (row : D → D →L[ℝ] D →L[ℝ] V)
    (v w : TangentSpace 𝓘(ℝ,D) (0:D)) :
    let G := physicalUpdate F Z 0 s (L*(s:ℝ))
    let e := chartAt D (0:D)
    let u := mvfderiv 𝓘(ℝ,D) (e : D→D) 0 v
    let u' := mvfderiv 𝓘(ℝ,D) (e : D→D) 0 w
    let P := nativePosition F 0 s
    let Q := P+(L*(s:ℝ)) • Z
    let U := actualPolarOperator (firstJetNormal (fderiv ℝ Q 0)).starProjection (firstJetNormal (fderiv ℝ P 0)).starProjection
    ∃ hg : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ G, shapeError F Z 0 s L row 0 u u' =
      L⁻¹ • (trueSecondForm G hg 0 (symmetricSquareProduct (TangentSpace 𝓘(ℝ,D) (0:D)) v w) : V) - U (row 0 u u') := by
  intro G e u u' P Q U
  have g : ContDiff ℝ ∞ G := hF.add ((hZ.comp ((contDiff_id.sub contDiff_const).const_smul ((s:ℝ)⁻¹))).const_smul _)
  refine ⟨g.contMDiff,?_⟩
  have hx : (0:D)∈e.source := mem_chart_source _ _
  have hy : (0:D)+(s:ℝ) • 0 = e 0 := by simp [e,chartAt_self_eq]
  have germ : G ∘ (e.symm : D→D) =ᶠ[nhds (e 0)] physicalUpdate F Z 0 s (L*(s:ℝ)) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  exact shapeError_trueSecondForm G g.contMDiff e (IsManifold.chart_mem_maximalAtlas (0:D)) 0 hx F Z 0 s L hL 0 hy germ row v w

#print axioms CriticalEmbedding.Installation.NativeShapePhysicalization.physicalUpdate
#print axioms CriticalEmbedding.Installation.NativeShapePhysicalization.recenter_physicalUpdate
#print axioms CriticalEmbedding.Installation.NativeShapePhysicalization.native_shape_germ
#print axioms CriticalEmbedding.Installation.NativeShapePhysicalization.shapeError_trueSecondForm
