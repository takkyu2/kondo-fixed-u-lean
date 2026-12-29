module

public import Kondo.ArrivalCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

variable [Fintype X] {σ : Spins π} {S R B : Finset V} {f F : Obs X} {α p : Gas.Tag}
  {W : List (Gas.Field X)} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop}

def touched (π : X → V) (l : List (Token X)) (S : Finset V) : Finset V :=
  l.foldr (fun m R => insert (π m.1) R) S

omit [Fintype X] in
theorem touched_vol (π : X → V) (l : List (Token X)) (S : Finset V) :
    vol (touched π l S) ≤ 4^l.length * vol S := by
  induction l with
  | nil => simp [touched]
  | cons m l ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    exact (vol_insert (π m.1) (touched π l S)).trans (by gcongr)

theorem good_attach (h : Gas.Good σ S f) (l : List (Token X)) : Gas.Good σ (touched π l S) (attach l f) := by
  induction l with
  | nil => exact h
  | cons m l ih => exact ih.add _ _

theorem travel_attach (tr : Travels π σ t P) (h : P S f p T) (l : List (Token X)) :
    P (touched π l S) (attach l f) (p + chargeSum l) (T + visits π t l) := by
  induction l with
  | nil => simpa [chargeSum,visits,hits,touched] using h
  | cons m l ih =>
    have hx := tr.add ih m.1 m.2
    rw [show chargeSum (m::l) = axis m.2 + chargeSum l by simp [chargeSum],visits_cons,
      add_comm (axis m.2),← add_assoc,add_comm (t _),← add_assoc]
    exact hx

omit [Fintype X] in
theorem charge_attach {D : Finset V → Obs X → ℝ → Prop} (tr : Charges π D t)
    (h : D S f T) (l : List (Token X)) :
    D (touched π l S) (attach l f) (T + visits π t l) := by
  induction l with
  | nil => simpa [visits,hits,touched] using h
  | cons m l ih =>
    rw [visits_cons,add_comm (t _),← add_assoc]
    exact tr ih m.1 m.2

end Reduction

end Kondo
