/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A convex foliation does not imply non-trapping (AH84, photon-sphere counterexample)

Rung 4b's `ConvexFoliation μ hR h` constrains `(h ∘ γ)''` only at critical points of `h ∘ γ` with
`h ≥ 0`, i.e. on and outside `∂Ω`. We show it does not imply `NonTrappingOn`: a radial conformal
factor supported well inside `Ω = ball 0 2` creates a **photon sphere**, a circle of radius `r₀`
on which `r μ'(r) = −1`, and the circle (at unit energy) is a closed trajectory of the cut-off
geodesic flow. It never leaves `Ω`, so `NonTrappingOn` fails for every `T`, while the spheres
`|x| = const` are still a convex foliation (the metric is flat near `{|x| ≥ 2}`).

Concretely `μ(x) = β(|x|²)` with `β` the smooth bump on `ℝ` equal to `1` on `[-1, 1]` and `0`
outside `(-2, 2)`. In terms of `t = |x|²` the photon-sphere condition is `2 t β'(t) = −1`, which
holds at some `t₀ ∈ [1/2, 2)` by the mean value and intermediate value theorems.

## Main results
* `convexFoliation_ball_outside`: the ball foliation lemma needs `1 + dμ(x)·x > 0` only where
  `|x| ≥ ρ`.
* `photonSphere_isTrajectory`: the circle is a trajectory of the cut-off flow.
* `convexFoliation_and_not_nonTrappingOn`: for every `R ≥ 2`, `ConvexFoliation` holds for
  `h = |x|² − 4` and `NonTrappingOn` on `ball 0 2` fails for every `T`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovPhotonSphere3D

open Real Metric Set Filter Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band NonTrappingOn
  energyBump_eq_one_of_mem)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (foliationRate ConvexFoliation
  ballDefining cutoffFactor foliationRate_ball fderiv_foliationRate_ball inner_accel)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-! ### The ball foliation only needs the radial condition outside `Ω` -/

/-- `convexFoliation_ball` with the radial condition only on `ρ ≤ |x| < R + 1`. -/
theorem convexFoliation_ball_outside {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ}
    (hR : 0 < R) (ρ : ℝ)
    (hrad : ∀ x : E3, ‖x‖ < R + 1 → 0 ≤ ballDefining ρ x → 0 < 1 + fderiv ℝ μ x x) :
    ConvexFoliation μ hR (ballDefining ρ) := by
  intro q _ hh0 hF0 hW
  rw [foliationRate_ball] at hF0
  have hWe : cutoffField μ hR q = cutoffFactor hR μ q • conformalSpray μ q := rfl
  rw [hWe] at hW ⊢
  have hc : cutoffFactor hR μ q ≠ 0 := fun h0 => hW (by simp [h0])
  have hv : q.2 ≠ 0 := fun h0 => hW (by simp [conformalSpray, h0])
  have hx : ‖q.1‖ < R + 1 := by
    have : spaceBump hR q.1 ≠ 0 := fun h0 => hc (by simp [cutoffFactor, h0])
    have := (spaceBump hR).support_eq ▸ (Function.mem_support.mpr this)
    simpa [spaceBump] using this
  have hxv : inner ℝ q.1 q.2 = 0 := by
    rcases mul_eq_zero.mp hF0 with h | h
    · exact absurd h hc
    · linarith
  rw [fderiv_foliationRate_ball hμ]
  simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_smul_left, hxv,
    RCLike.conj_to_real, mul_zero, zero_add]
  rw [inner_accel, hxv]
  simp only [conformalSpray, real_inner_self_eq_norm_sq]
  have hvn : 0 < ‖q.2‖ := norm_pos_iff.mpr hv
  have h1 := hrad q.1 hx hh0
  have : 0 < cutoffFactor hR μ q ^ 2 * ‖q.2‖ ^ 2 * (1 + fderiv ℝ μ q.1 q.1) := by positivity
  nlinarith

/-! ### The radial bump and its photon sphere -/

/-- The bump `β` on `ℝ`: `1` on `[-1, 1]`, `0` outside `(-2, 2)`. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The conformal factor `μ(x) = β(|x|²)`. -/
def photonμ (x : E3) : ℝ := bump (‖x‖ ^ 2)

lemma contDiff_photonμ : ContDiff ℝ (⊤ : ℕ∞) photonμ :=
  (bump.contDiff).comp (contDiff_norm_sq ℝ)

lemma hasFDerivAt_photonμ (x : E3) :
    HasFDerivAt photonμ (deriv bump (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x := by
  have hb : HasDerivAt bump (deriv bump (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    ((bump.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  exact hb.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt

lemma fderiv_photonμ (x w : E3) :
    fderiv ℝ photonμ x w = deriv bump (‖x‖ ^ 2) * (2 * inner ℝ x w) := by
  rw [(hasFDerivAt_photonμ x).fderiv]; simp [innerSL_apply_apply]

lemma gradient_photonμ (x : E3) :
    gradient photonμ x = (2 * deriv bump (‖x‖ ^ 2)) • x := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient, fderiv_photonμ, real_inner_smul_left]; ring

lemma deriv_bump_eq_zero_of_two_lt {t : ℝ} (ht : 2 < t) : deriv bump t = 0 := by
  have : bump =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact bump.zero_of_le_dist (by
      simp only [bump, Real.dist_eq, sub_zero]; rw [abs_of_pos (by linarith [mem_Ioi.mp hs])]
      exact (mem_Ioi.mp hs).le)
  rw [this.deriv_eq]; simp

lemma deriv_bump_half : deriv bump (1 / 2) = 0 := by
  have : bump =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
    exact bump.one_of_mem_closedBall (by
      simp only [bump, mem_closedBall, Real.dist_eq, sub_zero]
      exact abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
  rw [this.deriv_eq]; simp

/-- **The photon sphere exists**: some `t₀ ∈ [1/2, 2)` has `2 t₀ β'(t₀) = −1`. -/
theorem exists_photonSphere : ∃ t₀ : ℝ, 1 / 2 ≤ t₀ ∧ t₀ < 2 ∧ 2 * t₀ * deriv bump t₀ = -1 := by
  have hcd : Continuous (deriv bump) := (bump.contDiff (n := 1)).continuous_deriv le_rfl
  have hdiff : Differentiable ℝ bump := (bump.contDiff (n := 1)).differentiable one_ne_zero
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope bump (show (1 : ℝ) < 2 by norm_num)
    hdiff.continuous.continuousOn (fun t _ => (hdiff t).differentiableWithinAt)
  have h1 : bump 1 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  have h2 : bump 2 = 0 := bump.zero_of_le_dist (by simp [bump])
  rw [h1, h2] at hξd
  norm_num at hξd
  have hk : ContinuousOn (fun t => 2 * t * deriv bump t) (Icc (1 / 2) ξ) :=
    ((continuous_const.mul continuous_id).mul hcd).continuousOn
  have hmem : (-1 : ℝ) ∈ Icc (2 * ξ * deriv bump ξ) (2 * (1 / 2) * deriv bump (1 / 2)) := by
    rw [hξd, deriv_bump_half]; constructor <;> nlinarith [hξ.1]
  obtain ⟨t₀, ht₀, he⟩ := intermediate_value_Icc' (by linarith [hξ.1]) hk hmem
  exact ⟨t₀, ht₀.1, ht₀.2.trans_lt hξ.2, he⟩

/-! ### The circular trajectory -/

/-- The first two coordinate vectors. -/
abbrev e0 : E3 := EuclideanSpace.single 0 1
abbrev e1 : E3 := EuclideanSpace.single 1 1

lemma norm_sq_comb (a b : ℝ) : ‖a • e0 + b • e1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

lemma inner_comb (a b c d : ℝ) :
    inner ℝ (a • e0 + b • e1) (c • e0 + d • e1) = a * c + b * d := by
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left]
  ring

/-- The circle of radius `r` and angular speed `ω` in the `(e0, e1)`-plane, with its velocity. -/
def circle (r ω t : ℝ) : P3 :=
  ((r * Real.cos (ω * t)) • e0 + (r * Real.sin (ω * t)) • e1,
    (-(r * ω * Real.sin (ω * t))) • e0 + (r * ω * Real.cos (ω * t)) • e1)

lemma circle_fst_norm_sq (r ω t : ℝ) : ‖(circle r ω t).1‖ ^ 2 = r ^ 2 := by
  simp only [circle, norm_sq_comb]
  nlinarith [Real.sin_sq_add_cos_sq (ω * t)]

lemma circle_snd_norm_sq (r ω t : ℝ) : ‖(circle r ω t).2‖ ^ 2 = r ^ 2 * ω ^ 2 := by
  simp only [circle, norm_sq_comb]
  nlinarith [Real.sin_sq_add_cos_sq (ω * t)]

lemma circle_inner (r ω t : ℝ) : inner ℝ (circle r ω t).1 (circle r ω t).2 = 0 := by
  simp only [circle, inner_comb]; ring

lemma hasDerivAt_circle (r ω t : ℝ) :
    HasDerivAt (circle r ω) ((circle r ω t).2, (-ω ^ 2) • (circle r ω t).1) t := by
  have hc := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  have hs := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  simp only [mul_one] at hc hs
  unfold circle
  refine HasDerivAt.prodMk ?_ ?_
  · convert ((hc.const_mul r).smul_const e0).add ((hs.const_mul r).smul_const e1) using 1
    · funext y; simp only [Function.comp_apply, Pi.add_apply]
    · dsimp only; module
  · convert (((hs.const_mul (r * ω)).neg).smul_const e0).add
      ((hc.const_mul (r * ω)).smul_const e1) using 1
    · funext y; simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply]
    · dsimp only; module

/-- The photon-sphere data: radius `r₀ = √t₀` and speed `ω` with energy `1`. -/
structure PhotonData where
  t₀ : ℝ
  ht₀ : 1 / 2 ≤ t₀
  ht₂ : t₀ < 2
  hphot : 2 * t₀ * deriv bump t₀ = -1

/-- A choice of photon sphere. -/
def photonData : PhotonData :=
  let h := exists_photonSphere
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

/-- The radius `r₀ = √t₀`. -/
def r₀ : ℝ := Real.sqrt photonData.t₀

/-- The angular speed `ω = e^{-β(t₀)} / r₀`, so that the energy is `1`. -/
def ω₀ : ℝ := Real.exp (-bump photonData.t₀) / r₀

lemma r₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith [photonData.ht₀])

lemma r₀_sq : r₀ ^ 2 = photonData.t₀ := Real.sq_sqrt (by linarith [photonData.ht₀])

lemma r₀_lt_two : r₀ < 2 := by
  have := r₀_sq; have := photonData.ht₂; nlinarith [r₀_pos]

lemma energy_circle (t : ℝ) : conformalEnergy photonμ (circle r₀ ω₀ t) = 1 := by
  simp only [conformalEnergy, circle_snd_norm_sq, photonμ, circle_fst_norm_sq, r₀_sq]
  have hr := r₀_pos
  have : Real.exp (2 * bump photonData.t₀) * Real.exp (-bump photonData.t₀) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  simp only [ω₀, div_pow]
  field_simp
  rw [r₀_sq]; linear_combination photonData.t₀ * this

/-- **The photon sphere is a trajectory** of the cut-off flow, for `R ≥ 2`. -/
theorem photonSphere_isTrajectory {R : ℝ} (hR : 0 < R) (hR2 : 2 ≤ R) (t : ℝ) :
    HasDerivAt (circle r₀ ω₀) (cutoffField photonμ hR (circle r₀ ω₀ t)) t := by
  have hx : ‖(circle r₀ ω₀ t).1‖ = r₀ := by
    have := circle_fst_norm_sq r₀ ω₀ t
    rwa [sq_eq_sq₀ (norm_nonneg _) r₀_pos.le] at this
  have hχ : spaceBump hR (circle r₀ ω₀ t).1 = 1 := (spaceBump hR).one_of_mem_closedBall (by
    simp only [spaceBump, mem_closedBall, dist_zero_right, hx]; linarith [r₀_lt_two])
  have hψ : energyBump (conformalEnergy photonμ (circle r₀ ω₀ t)) = 1 := by
    rw [energy_circle]; exact energyBump_one
  convert hasDerivAt_circle r₀ ω₀ t using 1
  simp only [cutoffField, hχ, hψ, mul_one, one_smul, conformalSpray, fderiv_photonμ,
    circle_inner, mul_zero, zero_smul, zero_add, gradient_photonμ, circle_fst_norm_sq,
    circle_snd_norm_sq, r₀_sq, smul_smul]
  congr 2
  have hp := photonData.hphot
  rw [← r₀_sq] at hp ⊢
  linear_combination ω₀ ^ 2 * hp

/-- The flow from the photon-sphere point is the circle. -/
theorem flow_eq_circle {R : ℝ} (hR : 0 < R) (hR2 : 2 ≤ R) (t : ℝ) :
    conformalGeodesicFlow contDiff_photonμ hR t (circle r₀ ω₀ 0) = circle r₀ ω₀ t := by
  have hK := (cutoffField_bounds contDiff_photonμ hR).choose_spec.choose_spec.2
  have := ODE_solution_unique_univ (v := fun _ => cutoffField photonμ hR) (s := fun _ => univ)
    (f := fun t => conformalGeodesicFlow contDiff_photonμ hR t (circle r₀ ω₀ 0))
    (g := circle r₀ ω₀) (t₀ := 0)
    (fun _ => hK.lipschitzOnWith)
    (fun t => ⟨conformalGeodesicFlow_hasDerivAt contDiff_photonμ hR _ t, trivial⟩)
    (fun t => ⟨photonSphere_isTrajectory hR hR2 t, trivial⟩)
    (by simp [conformalGeodesicFlow_zero])
  exact congrFun this t

/-! ### The counterexample -/

/-- **A convex foliation does not give non-trapping.** For `μ(x) = β(|x|²)`, `Ω = ball 0 2`,
`h = |x|² − 4` and any `R ≥ 2`: `ConvexFoliation` holds, but `NonTrappingOn` fails for every `T`
(the photon sphere of radius `r₀ < 2` is a trapped trajectory on the energy band). -/
theorem convexFoliation_and_not_nonTrappingOn {R : ℝ} (hR : 0 < R) (hR2 : 2 ≤ R) :
    ConvexFoliation photonμ hR (ballDefining 2) ∧
      ∀ T, ¬ NonTrappingOn contDiff_photonμ hR (ball (0 : E3) 2) T := by
  refine ⟨convexFoliation_ball_outside contDiff_photonμ hR 2 fun x _ hx => ?_, fun T hNT => ?_⟩
  · have hx4 : 4 ≤ ‖x‖ ^ 2 := by simp only [ballDefining] at hx; linarith
    rw [fderiv_photonμ, deriv_bump_eq_zero_of_two_lt (by linarith)]; norm_num
  · have hin : ∀ t, (circle r₀ ω₀ t).1 ∈ closure (ball (0 : E3) 2) := fun t => by
      refine subset_closure (mem_ball_zero_iff.mpr ?_)
      have := circle_fst_norm_sq r₀ ω₀ t
      rw [sq_eq_sq₀ (norm_nonneg _) r₀_pos.le] at this
      rw [this]; exact r₀_lt_two
    have hE : conformalEnergy photonμ (circle r₀ ω₀ 0) ∈ band := by
      rw [energy_circle]; norm_num [band]
    obtain ⟨s, _, hout⟩ := hNT (circle r₀ ω₀ 0) (hin 0) hE
    rw [flow_eq_circle hR hR2] at hout
    exact hout (hin s)

end

end MathlibExt.Analysis.Scattering.CurvedPestovPhotonSphere3D
