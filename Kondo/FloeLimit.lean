module

public import Kondo.FloeSlope

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Real

/-- The squeeze also applies when the coupling, repulsion and monitored
temperature all vary with the box. -/
theorem quadratic_exponent {ι : Type} {l : Filter ι} {G θ : ι → ℝ}
    (hG : Tendsto G l (𝓝[>] (0:ℝ)))
    (hθ : ∀ᶠ i in l, θ i ∈ Set.Icc ((G i)^2/160) (2^59*(G i)^2)) :
    Tendsto (fun i => Real.log (θ i) / Real.log (G i)) l (𝓝 2) := by
  have rev {a b c : ℝ} (hc : c ≤ 0) (h : a ≤ b) : b/c ≤ a/c := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right h (inv_nonpos.mpr hc)
  have he : ∀ᶠ i in l, Real.log (2^59*(G i)^2) / Real.log (G i) ≤ Real.log (θ i) / Real.log (G i) ∧
      Real.log (θ i) / Real.log (G i) ≤ Real.log (1/160*(G i)^2) / Real.log (G i) := by
    filter_upwards [hθ,hG.eventually self_mem_nhdsWithin,hG.eventually (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))] with i hv hg hl
    have hp : 0 < G i := hg
    have hn := log_neg hp hl
    have ht := (div_pos (sq_pos_of_pos hp) (by norm_num : (0:ℝ) < 160)).trans_le hv.1
    exact ⟨rev hn.le (log_le_log ht hv.2),
      rev hn.le (log_le_log (mul_pos (by norm_num)
        (sq_pos_of_pos hp)) (by linarith only [hv.1]))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((log_quadratic (by positivity : (0:ℝ) < 2^59)).comp hG)
    ((log_quadratic (by norm_num : (0:ℝ) < 1/160)).comp hG)
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem fixed_exponent {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    Tendsto (fun g => Real.log (cubeTc g u) / Real.log g) (𝓝[>] (0:ℝ)) (𝓝 2) :=
  quadratic_exponent (G:=fun x => x) (θ:=fun g => cubeTc g u) tendsto_id
    ((fixed_eventual hu hu').mono fun _ h => h.2)

end Chrono

end Reduction

end Kondo
