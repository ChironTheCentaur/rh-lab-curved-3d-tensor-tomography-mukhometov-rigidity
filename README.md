# Curved 3D Tensor Tomography (PSU 2015), Mukhometov Rigidity & General-Metric Croke Volume Rigidity (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of four curved Riemannian geometric inverse problem milestones:

1. **`curved_3d_symmetric_2tensor_tomography_strictly_convex`** — **Paternain–Salo–Uhlmann (2015, *Math. Ann.* 363)**: solenoidal injectivity of the curved 3D symmetric 2-tensor X-ray transform on strictly convex balls under non-positive curvature (zero non-trapping assumption).
2. **`curved_bowl_no_conjugate_points_3D`** — Unconditional Jacobi-field proof that the curved 3D conformal bowl metric `e^{2 ε ‖x‖²} I` has no conjugate points on `ball 0 (L'' / 2)`.
3. **`mukhometov_conformal_rigidity_3D_bowl`** — Unconditional curved 3D Mukhometov conformal boundary rigidity against the curved bowl metric from equal Riemannian boundary distances on `∂Q_L`.
4. **`general_metric_croke_volume_rigidity`** — **Croke (1991, *J. Diff. Geom.* 33)**: volume rigidity for **arbitrary smooth Riemannian cometrics** `G₁, G₂` (no conformal or diagonal structure assumed) from equal unit-speed boundary travel times via the general-metric Hamiltonian Santaló formula.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
