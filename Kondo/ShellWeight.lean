module

public import Kondo.ShellSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {m n : ℕ} {dt T s t r e a x : ℝ} {E : Levels (oneBody (cubeJ m))}

theorem cube_layer (m : ℕ) (hs : 0 < s) :
    avg (fun k : CubeFreq m => layer s (cubeE k)) ≤ 6*s := by
  let a : ℝ := (↑(4*m+6):ℝ)/4
  have ha : 0 < a := by unfold a; positivity
  have h1 (k : CubeFreq m) : layer s (cubeE k) ≤ a^2*shellRate (a*s) (shell k) := by
    have hy : 0 < (shell k:ℝ)+1 := by positivity
    have he : (shell k:ℝ)+1 ≤ a*cubeE k := by
      unfold a
      linarith only [shell_energy k,Nat.cast_nonneg (α := ℝ) (shell k)]
    simpa only [shellRate,add_sub_cancel_right] using layer_scalar hs ha (cubeE_pos k) hy he
  apply (avg_mono h1).trans
  rw [avg,div_le_iff₀ (by positivity),← Finset.mul_sum]
  have hh := (shell_sum m (shellRate (a*s)) (fun j => by unfold shellRate; positivity)).trans
    (mul_le_mul_of_nonneg_left (shell_total (mul_pos ha hs) _) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg a)).trans_eq ?_
  simp only [CubeFreq,Period,Fintype.card_prod,ZMod.card,Nat.cast_mul,a]
  ring

theorem layer_row (E : Levels (oneBody (cubeJ m))) (x : Cube m) (hs : 0 < s) :
    ∑ k, layer s (E.e k) * E.U x k^2 ≤ 6*s := by
  have hb (t : ℝ) (ht : 0 < t) :
      qRow t E.e (E.U x)-qRow s E.e (E.U x) ≤ 6*s := by
    rw [qRow_eq (to_free E) cube_symm ht,qRow_eq (to_free E) cube_symm hs,
      (cube_modes x).q cube_symm ht,(cube_modes x).q cube_symm hs,
      avg,avg,← sub_div,← sum_sub_distrib]
    apply le_trans _ (cube_layer m hs)
    apply avg_mono
    intro k
    rw [layer_eq _ (cubeE_pos k).ne']
    gcongr
    · exact sq_pos_of_pos (cubeE_pos k)
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hq : ContinuousAt (fun t => qRow t E.e (E.U x)) (0:ℝ) := by
    unfold ContinuousAt qRow
    apply tendsto_finsetSum
    intro k _
    apply Filter.Tendsto.mul_const
    exact (by fun_prop : ContinuousAt (fun t : ℝ => t^2+E.e k^2) 0).inv₀ (by
      simpa using pow_ne_zero 2 (no_zero E k))
  have hz : Tendsto (fun t => qRow t E.e (E.U x)) (𝓝[>] 0) (𝓝 (qRow 0 E.e (E.U x))) :=
    hq.continuousWithinAt.tendsto
  have ht := le_of_tendsto (hz.sub_const (qRow s E.e (E.U x)))
    (b := 6*s) (by filter_upwards [self_mem_nhdsWithin] with t ht using hb t ht)
  simp only [qRow,zero_pow (by decide : 2 ≠ 0),zero_add,← sum_sub_distrib,← sub_mul] at ht
  simpa only [fun k => layer_eq s (no_zero E k)] using ht

end Mesh

end Kondo
