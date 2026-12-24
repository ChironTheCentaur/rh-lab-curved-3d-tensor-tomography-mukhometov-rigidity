/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import Curved3DTensorTomographyMukhometov

/-!
# Solution: Curved 3D Tensor Tomography (PSU 2015), Mukhometov Rigidity & General-Metric Croke Volume Rigidity
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace Curved3DTensorTomographyMukhometovChallenge
open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Phase (d : ℕ) := Ed d × Ed d
abbrev AnisoMatR (d : ℕ) := Ed d → Matrix (Fin d) (Fin d) ℝ

def openCube (d : ℕ) (L : ℝ) : Set (Ed d) := {x | ∀ i, |x i| < L / 2}
def tilt (ε : ℝ) (x : Ed 3) : ℝ := ε * x 0
noncomputable def bowlFactor (ε : ℝ) (x : Ed 3) : ℝ := ε * ‖x‖ ^ 2

noncomputable def conformalSpray {d : ℕ} (μ : Ed d → ℝ) (q : Phase d) : Phase d :=
  (q.2, (-2 * fderiv ℝ μ q.1 q.2) • q.2 + (‖q.2‖ ^ 2) • gradient μ q.1)

noncomputable def conformalEnergy {d : ℕ} (μ : Ed d → ℝ) (q : Phase d) : ℝ :=
  Real.exp (2 * μ q.1) * ‖q.2‖ ^ 2

noncomputable def spaceBump {d : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) :=
  ⟨R, R + 1, hR, by linarith⟩

noncomputable def energyBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def cutoffField {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * energyBump (conformalEnergy μ q)) • conformalSpray μ q

noncomputable def conformalFlow {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R)
    (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon
    (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (cutoffField μ hR (γ s)) s) t

def tensorDatum (μ : Ed 3 → ℝ) (φ : ℝ → ℝ) (f : Fin 3 → Fin 3 → Ed 3 → ℝ) (p : Phase 3) : ℝ :=
  φ (conformalEnergy μ p) * ∑ i, ∑ j, f i j p.1 * p.2 i * p.2 j

def XRayLineVanishes (μ : Ed 3 → ℝ) {R : ℝ} (hR : 0 < R) (Ω : Set (Ed 3)) (F : Phase 3 → ℝ) : Prop :=
  ∀ p : Phase 3, p.1 ∈ frontier Ω → ∫ t, F (conformalFlow μ hR t p) = 0

noncomputable def dμ (μ : Ed 3 → ℝ) (i : Fin 3) (x : Ed 3) : ℝ :=
  fderiv ℝ μ x (EuclideanSpace.single i 1)

noncomputable def conformalChristoffel (μ : Ed 3 → ℝ) (k i j : Fin 3) (x : Ed 3) : ℝ :=
  (if k = i then dμ μ j x else 0) + (if k = j then dμ μ i x else 0) -
    (if i = j then dμ μ k x else 0)

noncomputable def symDeriv (μ : Ed 3 → ℝ) (W : Fin 3 → Ed 3 → ℝ) (i j : Fin 3) (x : Ed 3) : ℝ :=
  (fderiv ℝ (W j) x (EuclideanSpace.single i 1) + fderiv ℝ (W i) x (EuclideanSpace.single j 1)) / 2
    - ∑ k, conformalChristoffel μ k i j x * W k x

noncomputable def polarRadius {d : ℕ} (μ : Ed d → ℝ) (p v : Ed d) : ℝ :=
  Real.exp (μ p) * ‖v‖

noncomputable def polarDir {d : ℕ} (μ : Ed d → ℝ) (p v : Ed d) : Ed d :=
  (polarRadius μ p v)⁻¹ • v

noncomputable def expPolar {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (p v : Ed d) : Ed d :=
  (conformalFlow μ hR (polarRadius μ p v) (p, polarDir μ p v)).1

def polarDomain {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (p : Ed d) (U : Set (Ed d)) : Set (Ed d) :=
  {v | v ≠ 0 ∧ ∀ s ∈ Ioc (0 : ℝ) 1, expPolar μ hR p (s • v) ∈ U}

def NoConjugatePointsOn {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (U : Set (Ed d)) : Prop :=
  ∀ p ∈ U, ∀ v ∈ polarDomain μ hR p U, Function.Surjective (fderiv ℝ (expPolar μ hR p) v)

noncomputable def expConformalMetric {d : ℕ} (μ : Ed d → ℝ) : AnisoMatR d :=
  fun x => Real.exp (2 * μ x) • (1 : Matrix (Fin d) (Fin d) ℝ)

noncomputable def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Ed d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))

noncomputable def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Ed d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)

def AdmissibleCurve {d : ℕ} (Ω : Set (Ed d)) (p q : Ed d) (γ : ℝ → Ed d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ

noncomputable def riemDist {d : ℕ} (Ω : Set (Ed d)) (g : AnisoMatR d) (p q : Ed d) : ℝ :=
  sInf ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})

noncomputable def metricHam {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ :=
  1 / 2 * ⟪q.2, G q.1 q.2⟫

noncomputable def momGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))

noncomputable def posGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))

noncomputable def hamField {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Phase d :=
  (momGrad H q, -posGrad H q)

noncomputable def hamBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

noncomputable def hamCutoffField {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * hamBump (H q)) • hamField H q

noncomputable def hamFlowEps {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R)
    (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon
    (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField H hR (γ s)) s) t

noncomputable def faceSign (s : Bool) : ℝ := if s then 1 else -1

def openFace {d : ℕ} (L : ℝ) (i : Fin d) (s : Bool) : Set (Ed d) :=
  {x | x i = faceSign s * L / 2 ∧ ∀ j, j ≠ i → |x j| < L / 2}

def inflowSetH {d : ℕ} (H : Phase d → ℝ) (L a b : ℝ) : Set (Phase d) :=
  {q | (∃ i : Fin d, ∃ s : Bool, q.1 ∈ openFace L i s ∧ faceSign s * momGrad H q i < 0) ∧
    H q ∈ Icc a b}

def IsNonTrappingBandH {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (L a b : ℝ) : Prop :=
  ∀ q : Phase d, q.1 ∈ openCube d L → H q ∈ Icc a b →
    ∃ t, 0 ≤ t ∧ (hamFlowEps H hR t q).1 ∉ openCube d L

noncomputable def travelTimeH {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (L : ℝ) (q : Phase d) : ℝ :=
  sInf {t | 0 < t ∧ (hamFlowEps H hR t q).1 ∉ openCube d L}

section FlowBridge

private lemma conformalFlow_eq {d : ℕ} {μ : Ed d → ℝ}
    (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    conformalFlow μ hR t q =
      MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow hμ hR t q := by
  have hex : ∃ γ : ℝ → Phase d, γ 0 = q ∧ ∀ s, HasDerivAt γ (cutoffField μ hR (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow hμ hR s q,
      MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_zero hμ hR q,
      fun s => MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_hasDerivAt hμ hR q s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_unique
    (MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.cutoffField_bounds hμ hR).choose_spec.choose_spec.1
    (MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.cutoffField_bounds hμ hR).choose_spec.choose_spec.2
    hspec.1 hspec.2 t

private lemma expPolar_eq {d : ℕ} {μ : Ed d → ℝ}
    (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) {R : ℝ} (hR : 0 < R) (p : Ed d) :
    expPolar μ hR p =
      MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.expPolar hμ hR p := by
  funext v
  simp only [expPolar, MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.expPolar]
  rw [conformalFlow_eq hμ hR]
  rfl

private lemma polarDomain_eq {d : ℕ} {μ : Ed d → ℝ}
    (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) {R : ℝ} (hR : 0 < R) (p : Ed d) (U : Set (Ed d)) :
    polarDomain μ hR p U =
      MathlibExt.Analysis.Scattering.ConformalMukhometov3D.polarDomain hμ hR p U := by
  ext v
  simp only [polarDomain, MathlibExt.Analysis.Scattering.ConformalMukhometov3D.polarDomain,
    expPolar_eq hμ hR p]

private lemma noConjugatePointsOn_iff {d : ℕ} {μ : Ed d → ℝ}
    (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) {R : ℝ} (hR : 0 < R) (U : Set (Ed d)) :
    NoConjugatePointsOn μ hR U ↔
      MathlibExt.Analysis.Scattering.ConformalMukhometov3D.NoConjugatePointsOn hμ hR U := by
  simp only [NoConjugatePointsOn,
    MathlibExt.Analysis.Scattering.ConformalMukhometov3D.NoConjugatePointsOn,
    polarDomain_eq hμ hR, expPolar_eq hμ hR]

private lemma hamFlowEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    hamFlowEps (metricHam G) hR t q =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow
        (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG.smooth) hR
        (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG R) t q := by
  set hH := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG.smooth
  set hc := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG R
  have hex : ∃ γ : ℝ → Phase d, γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField (metricHam G) hR (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow hH hR hc s q,
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_zero hH hR hc q,
      fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_hasDerivAt hH hR hc q s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_unique hH hR hc hspec.1 hspec.2 t

end FlowBridge

theorem curved_3d_symmetric_2tensor_tomography_strictly_convex {R ε ρ : ℝ} (hR : 0 < R)
    (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0)
    {f : Fin 3 → Fin 3 → Ed 3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : Ed 3) ρ)
    (hI : XRayLineVanishes (tilt ε) hR (ball (0 : Ed 3) ρ) (tensorDatum (tilt ε) φ f)) :
    ∃ W : Fin 3 → Ed 3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
      (∀ k, ∀ x ∈ frontier (ball (0 : Ed 3) ρ), W k x = 0) ∧
      ∀ x ∈ ball (0 : Ed 3) ρ, ∀ i j, f i j x = symDeriv (tilt ε) W i j x := by
  have hI' : MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.XRayLineVanishes
      (MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.contDiff_tilt ε) hR
      (ball (0 : Ed 3) ρ)
      (MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D.tensorDatum
        (MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.tilt ε) φ f) := by
    intro p hp
    have h1 := hI p hp
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← conformalFlow_eq (MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D.contDiff_tilt ε) hR]
    rfl
  exact MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D.exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex
    (R := R) (hR := hR) hε hεR hρ hρR hφ ha hb hφE hs hφs hf hfs hfΩ hI'

theorem curved_bowl_no_conjugate_points_3D {ε R L'' : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hL'' : 0 < L'') (hRL : Real.sqrt 3 * (L'' / 2) ≤ R)
    (hsmall : 400 * ε * (5 * (Real.sqrt 3 * (L'' / 2)) + 1) ^ 2 ≤ 1) :
    NoConjugatePointsOn (bowlFactor ε) hR (ball (0 : Ed 3) (L'' / 2)) :=
  (noConjugatePointsOn_iff (MathlibExt.Analysis.Scattering.ConformalMukhometov3D.contDiff_bowlFactor ε) hR _).mpr
    (MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.bowl_noConjugatePointsOn_ball
      hR hε hL'' hRL hsmall)

theorem mukhometov_conformal_rigidity_3D_bowl {μ : Ed 3 → ℝ}
    (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    {ε R : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L')
    (hL'L : Real.sqrt 3 * L' < L'') (hRL : Real.sqrt 3 * (L'' / 2) ≤ R) {M : ℝ}
    (hsmall : 400 * ε * (5 * (Real.sqrt 3 * (L'' / 2)) + 1) ^ 2 ≤ 1)
    (hg : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → 6 * (‖x‖ * ‖gradient μ x‖) ≤ 1)
    (hM : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → |μ x| ≤ M)
    (hc : ∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ μ x x)
    (hconj : NoConjugatePointsOn μ hR (ball 0 (L'' / 2)))
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric (bowlFactor ε)) p p') :
    ∀ x ∈ closure (openCube 3 L), μ x = bowlFactor ε x :=
  MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.mukhometov_conformal_rigidity_3D_bowl
    hμ hR hε hL hLL hL'L hRL hsmall hg hM hc
    ((noConjugatePointsOn_iff hμ hR _).mp hconj) hdist

theorem general_metric_croke_volume_rigidity {d : ℕ} (hd : 0 < d)
    {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₁)
    (hG₁_sym : ∀ x u w, ⟪G₁ x u, w⟫ = ⟪u, G₁ x w⟫)
    (hG₁_pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G₁ x u⟫)
    (hG₂_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₂)
    (hG₂_sym : ∀ x u w, ⟪G₂ x u, w⟫ = ⟪u, G₂ x w⟫)
    (hG₂_pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G₂ x u⟫)
    {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R)
    (hNT₁ : IsNonTrappingBandH (metricHam G₁) hR L (1 / 2) (1 / 2))
    (hNT₂ : IsNonTrappingBandH (metricHam G₂) hR L (1 / 2) (1 / 2))
    (hbd : ∀ y ∈ frontier (openCube d L), G₁ y = G₂ y)
    (hτ : ∀ q ∈ inflowSetH (metricHam G₁) L (1 / 2) (1 / 2),
      travelTimeH (metricHam G₁) hR L q = travelTimeH (metricHam G₂) hR L q) :
    ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₁ x).det)⁻¹ =
      ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₂ x).det)⁻¹ := by
  let hG₁ : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G₁ :=
    ⟨hG₁_sm, hG₁_sym, hG₁_pos⟩
  let hG₂ : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G₂ :=
    ⟨hG₂_sm, hG₂_sym, hG₂_pos⟩
  refine MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.volume_eq_of_unitTravelTime_eq
    hd hG₁ hG₂ hR hL hRL ?_ ?_ hbd ?_
  · intro q hq hE
    obtain ⟨t, ht0, hout⟩ := hNT₁ q hq hE
    refine ⟨t, ht0, ?_⟩
    rwa [← hamFlowEps_eq hG₁ hR t q]
  · intro q hq hE
    obtain ⟨t, ht0, hout⟩ := hNT₂ q hq hE
    refine ⟨t, ht0, ?_⟩
    rwa [← hamFlowEps_eq hG₂ hR t q]
  · intro q hq
    have h1 := hτ q hq
    change sInf {t | 0 < t ∧ (hamFlowEps (metricHam G₁) hR t q).1 ∉ openCube d L} =
      sInf {t | 0 < t ∧ (hamFlowEps (metricHam G₂) hR t q).1 ∉ openCube d L} at h1
    change sInf {t | 0 < t ∧ (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow
        (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG₁.smooth) hR
        (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG₁ R) t q).1 ∉
        MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.openCube d L} =
      sInf {t | 0 < t ∧ (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow
        (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG₂.smooth) hR
        (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG₂ R) t q).1 ∉
        MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.openCube d L}
    have hset₁ : {t | 0 < t ∧ (hamFlowEps (metricHam G₁) hR t q).1 ∉ openCube d L} =
        {t | 0 < t ∧ (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow
          (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG₁.smooth) hR
          (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG₁ R) t q).1 ∉
          MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.openCube d L} := by
      ext t; simp only [Set.mem_ofPred_eq, hamFlowEps_eq hG₁ hR t q]; rfl
    have hset₂ : {t | 0 < t ∧ (hamFlowEps (metricHam G₂) hR t q).1 ∉ openCube d L} =
        {t | 0 < t ∧ (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow
          (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG₂.smooth) hR
          (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG₂ R) t q).1 ∉
          MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.openCube d L} := by
      ext t; simp only [Set.mem_ofPred_eq, hamFlowEps_eq hG₂ hR t q]; rfl
    rw [← hset₁, ← hset₂]
    exact h1

end Curved3DTensorTomographyMukhometovChallenge
end
