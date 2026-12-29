module

public import Kondo.OmitCost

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

open Kondo.Gas

variable {X I : Type} {x : X} {f : Obs X} {T : Gas.Field X → I}
  {a b c d g u dt p t : ℝ} {Z : List X} {Y : List I} {C : I → I → ℝ}
  {A B H : Gas.State X Mark I}

structure MildRow (dt g u p : ℝ) : Prop where
  nn : 0 ≤ dt
  time : dt ≤ 1
  spin : |g| ≤ 1
  hub : |u| ≤ 1
  fee : 1 ≤ p

theorem MildRow.nnfee (h : MildRow dt g u p) : 0 ≤ p := zero_le_one.trans h.fee

theorem MildRow.amplitude (h : MildRow dt g u p) (T : Gas.Field X → I)
    (x : X) (v : Vertex) : |(sourceData T dt g 0).amp x v| ≤ dt := by
  rcases v with _|⟨a,s⟩
  · simpa [sourceData] using h.nn
  simp only [sourceData,abs_mul,abs_neg,abs_div,sg_abs,cross_abs,mul_one]
  rw [abs_of_nonneg h.nn]
  apply mul_le_of_le_one_right h.nn
  norm_num
  linarith [h.spin]

theorem Uniform.fork (h : Uniform T Y p d A) (hp : 1 ≤ p) (hf : Paid a f)
    (x : X) (v : Vertex) (W : List (Gas.Field X)) :
    let D := sourceData T dt g 0
    |prependPair (D.fork x v) (A (addAt x (D.mark v) f)) (W.map T ++ Y)| ≤
      a*d*p^W.length*p^2 := by
  intro D
  have hv := h.2 (hf.atSlot x (D.mark v))
  rcases v with _|⟨z,s⟩
  · exact (hv W).trans (le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg hf.pos h.1) (pow_nonneg (zero_le_one.trans hp) _))
      (one_le_pow₀ hp))
  have hx := hv ((true,x,Gas.flip (axis z) s)::(false,x,s)::W)
  simp only [List.map_cons,List.cons_append,List.length_cons,pow_succ] at hx
  exact hx.trans_eq (by ring)

theorem Uniform.put (h : Uniform T Y p d A) (r : MildRow dt g u p) (x : X) :
    Uniform T Y p (7*dt*p^2*d) ((sourceData T dt g 0).put x A) := by
  have hp := r.nn
  have hd := h.1
  refine ⟨by positivity,fun a f hf W => ?_⟩
  rw [Data.put_at,Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => dt*(a*d*p^W.length*p^2)) fun v _ => ?_).trans ?_)
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul (r.amplitude T x v) (h.fork (g:=g) (dt:=dt) r.fee hf x v W) (abs_nonneg _) hp
  rw [sum_const,card_univ,nsmul_eq_mul]
  norm_num [Vertex,Dir]
  exact le_of_eq (by ring)

end Chrono

end Reduction

end Kondo
