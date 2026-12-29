module

public import Kondo.CliffCharge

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

variable {V : Type} [Fintype V] {n : ℕ} {z : Lab V} {g : ℝ}
  {l : Pick V n} {W : List (Strand V n)}

set_option exponentiation.threshold 2048

theorem Clear.charge_cut (h : Clear z g n) (d : Token (Slot V n)) (hw : W.length = 3)
    (i : Strand V n) : |Wick.cut (z.F n) i W (z.value [d])| ≤ 15*z.mass := by
  have hh (j k l : Strand V n) : |z.F n i j * z.value [d] [k,l]| ≤ 1*(5*z.mass) :=
    pair_bill (z.free_unit h.count i j) (h.direct d k l)
  match W with
  | [j,k,l] =>
    simp only [cut_cons,cut_nil,smul_eq_mul,sub_zero]
    exact (abs_sub _ _).trans ((add_le_add (hh j k l) ((abs_sub _ _).trans
      (add_le_add (hh k j l) (hh l j k)))).trans_eq (by ring))
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hw

theorem Clear.charge_high (h : Clear z g n) (d : Token (Slot V n)) {P : Pane V n}
    (hp : Shade z P) : HighFour P (z.value [d]) (31*z.mass) := by
  have hm := z.mass_pos
  intro i W hw
  have hh := hp.high.field (fun k => z.value [d] (k::W))
    (fun k => Wick.cut (z.F n) k W (z.value [d])) (z.force [d] W)
    (z.field_rule [d] W) (a:=15*z.mass) (b:=z.mass/2^187)
    (by positivity) (by positivity) (h.charge_cut d hw) (h.charge_four d hw) i
  exact hh.trans (by unfold level₂; linarith only [hm])

end Chrono

end Reduction

end Kondo
