/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Curved 3D Tensor Tomography (PSU 2015), Mukhometov Rigidity & General-Metric Croke Volume Rigidity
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

/-- **Curved 3D Symmetric 2-Tensor Tomography on Strictly Convex Balls (PSU 2015):**
for the negatively curved conformal metric `e^{2 ε x₀} δ` (`0 ≤ ε`, `ε (R + 1) ≤ 1/6`) on `B(0, ρ)`
(`0 < ρ ≤ R`), given a `C³` energy cutoff `φ` supported in `[a, b] ⊆ [3/4, 5/4]` with `φ(s²) ≠ 0`
(`s > 0`), any symmetric `C³` 2-tensor `f` supported in `B(0, ρ)` whose energy-weighted geodesic
X-ray integral `XRayLineVanishes (tilt ε) hR (ball 0 ρ) (tensorDatum (tilt ε) φ f)` vanishes over
all geodesics starting on `∂B(0, ρ)` is a potential tensor `f = dˢ W` for a `C³` covector field `W`
vanishing on `∂B(0, ρ)` (zero non-trapping assumption). -/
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
  sorry

/-- **Curved Bowl No-Conjugate-Points Theorem in 3D:**
the curved conformal bowl metric `μ_ε(x) = ε ‖x‖²` (`0 ≤ ε`, `400 ε (5 √3 L''/2 + 1)² ≤ 1`)
unconditionally has no conjugate points on `ball 0 (L'' / 2)`. -/
theorem curved_bowl_no_conjugate_points_3D {ε R L'' : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hL'' : 0 < L'') (hRL : Real.sqrt 3 * (L'' / 2) ≤ R)
    (hsmall : 400 * ε * (5 * (Real.sqrt 3 * (L'' / 2)) + 1) ^ 2 ≤ 1) :
    NoConjugatePointsOn (bowlFactor ε) hR (ball (0 : Ed 3) (L'' / 2)) := by
  sorry

/-- **Curved 3D Mukhometov Conformal Boundary Rigidity against the Bowl Metric:**
for `0 < L < L'`, `√3 L' < L''`, `√3 (L''/2) ≤ R`, and `0 ≤ ε` with `400 ε (5 √3 L''/2 + 1)² ≤ 1`,
any smooth conformal factor `μ` satisfying `6 ‖x‖ ‖∇μ(x)‖ ≤ 1` and `|μ(x)| ≤ M` on
`closedBall 0 (√3 L''/2)`, radial convexity `-1 < fderiv ℝ μ x x` on `sphere 0 (L''/2)`, and
`NoConjugatePointsOn μ hR (ball 0 (L''/2))` whose Riemannian boundary distances on `∂Q_L` (over
`C¹` curves in `closure Q_L`) match the curved bowl metric `e^{2 ε ‖x‖²} I` satisfies
`μ = ε ‖x‖²` everywhere on `closure Q_L`. -/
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
    ∀ x ∈ closure (openCube 3 L), μ x = bowlFactor ε x := by
  sorry

/-- **General-Metric Croke Volume Rigidity (Croke 1991, via General-Metric Santaló):**
for ANY two smooth symmetric positive-definite cometrics `G₁, G₂` on `ℝ^d` (`d > 0`, no conformal
or diagonal structure assumed), if `G₁ = G₂` on `∂Q_L`, both are non-trapping on the unit energy
shell `H = 1/2`, and their unit-speed travel times agree on all inward boundary data, then their
Riemannian volumes `∫_{Q_L} (√det G_k)⁻¹ dx` are equal. -/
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
  sorry

end Curved3DTensorTomographyMukhometovChallenge
end
