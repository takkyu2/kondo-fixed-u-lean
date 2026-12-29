module

public import Kondo.OmitStep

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

def stepPrice (p : ℝ) := 7*p^2 + p^4 + 7*p^6

def excess (T : Gas.Field X → I) (dt u : ℝ) (x : X) (A : Gas.State X Mark I) :=
  (quartic (dt*u) (twin T x true) (twin T x false)).comp A - A

theorem Uniform.four (h : Uniform T Y p d A) (r : MildRow dt g u p) (x : X) :
    Uniform T Y p (dt*p^4*d) (excess T dt u x A) := by
  have hd := r.nn
  have hp := r.nnfee
  have hn := h.1
  refine ⟨by positivity,fun a f hf W => ?_⟩
  let P := [(true,x,false),(false,x,false),(true,x,true),(false,x,true)]
  change |A f (W.map T ++ Y) - dt*u*A f ((P++W).map T ++ Y) - A f (W.map T ++ Y)| ≤ _
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_nonneg hd]
  refine (mul_le_mul (mul_le_of_le_one_right hd r.hub)
    (h.2 hf (P++W)) (abs_nonneg _) hd).trans_eq ?_
  rw [List.length_append,pow_add,show P.length = 4 from rfl]
  ring

theorem Uniform.change (h : Uniform T Y p d A) (r : MildRow dt g u p) (x : X) :
    Uniform T Y p (dt*stepPrice p*d) (sweep T dt g u x A - A) := by
  let F := sourceData T dt g 0
  have he : sweep T dt g u x A - A = F.put x A + excess T dt u x (F.layer x A) := by
    rw [excess,show sweep T dt g u x A = (quartic (dt*u) (twin T x true)
      (twin T x false)).comp (F.layer x A) from rfl,Data.layer_at]
    abel
  rw [he]
  have hl : Uniform T Y p (d+7*dt*p^2*d) (F.layer x A) := h.add (h.put r x)
  refine ((h.put r x).add (hl.four r x)).raise r.nnfee ?_
  have ht := r.nn
  have hd := h.1
  unfold stepPrice
  linarith only [mul_le_mul_of_nonneg_left r.time (show 0 ≤ 7*dt*p^6*d by positivity)]

end Chrono

end Reduction

end Kondo
