module

public import Kondo.BreakPoint

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

variable {ω : Op V →ₗ[ℝ] ℝ} {r : ℝ}

theorem differential (hω : State ω) (i : V) (hz : ω (atSite i locZ) = 0)
    (w : V → ℝ) (hg : 0 < g)
    (he' : ∀ a : ℝ, 0 < a → a ≤ 2^23*g → ω (twist w a) ≠ 0 →
      |read ω w a i - a*w i/4| ≤ a*(a + r)) :
    |ω (atSite i locZ * M w) - w i/4| ≤ r := by
  have hnz : ω (twist w 0) ≠ 0 := by rw [twist_zero,hω.1];norm_num
  have he := ((twist_trace ω w).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually_ne hnz
  have hd := ((read_limit hω w i hz).sub_const (w i/4)).abs
  have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := hi.add_const r
  rw [zero_add] at hl
  apply le_of_tendsto_of_tendsto hd hl
  filter_upwards [self_mem_nhdsWithin,he,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : 0 < 2^23*g))] with a ha hn ha'
  have hp : 0 < a := ha
  have hb := he' a hp (le_of_lt ha') hn
  change |read ω w a i / a - w i/4| ≤ _
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,← mul_div_assoc,mul_comm _ a]
  exact hb

end Impulse

end Reduction

end Kondo
