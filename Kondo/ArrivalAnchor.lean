module

public import Kondo.ArrivalBound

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

theorem ChargedBound.anchor (h : ChargedBound A σ c r (-1) 1)
    (hu : Majorant A σ r (-1) 1) (hr : 0 < r) (hα : α ≠ 0) (y : Bool)
    (hf : Gas.anchor c σ i α S f T) (w : Gas.Field X) :
    |A y f [w]| ≤ r * vol S * T := by
  have := vol_pos S
  rcases hf with ⟨hg,hT|⟨B,hd,rfl,hq,hT⟩⟩
  · have hh := hu y (W := [w]) hg (by simp)
    simp only [List.length_singleton,pow_one,one_mul] at hh
    exact hh.trans (le_mul_of_one_le_right (by positivity) hT)
  have hh := h y (W := [w]) (disjoint_singleton_left.mpr hd) hg hα hq (by simp)
  simp only [List.length_singleton,pow_one,one_mul,price,sum_singleton] at hh
  exact hh.trans (by gcongr)

def sitePair (π : X → V) (c : Rates X V) :=
  via (fun m : Token X => π m.1) (fun i j => c.D i j/2)

omit [Fintype X] in
theorem charge_collision (π : X → V) (c : Rates X V) (x : Token X) (l : List (Token X)) :
    2*collision (sitePair π c) (l++[x]) = visits π (c.D (π x.1)) l := by
  simp only [collision,List.reverse_append,List.reverse_singleton,List.cons_append,
    List.nil_append]
  rw [show hits (sitePair π c x) l.reverse = hits (sitePair π c x) l by
    simp [hits,List.map_reverse]]
  induction l with
  | nil => simp [visits,hits]
  | cons u l ih =>
    rw [visits_cons,show hits (sitePair π c x) (u::l) = c.D (π x.1) (π u.1)/2 +
      hits (sitePair π c x) l by rfl,mul_add,ih]
    ring

end Reduction

end Kondo
