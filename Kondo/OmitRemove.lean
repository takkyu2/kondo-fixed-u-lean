module

public import Kondo.OmitState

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

theorem ticks_length (V : Type) [Fintype V] (n : ℕ) :
    (ticks V n).length = n * Fintype.card V := by
  have he : (ticks V n).toFinset = univ := by ext x; simp [(tick_surface V n).2]
  rw [← List.toFinset_card_of_nodup (tick_surface V n).1,he,card_univ]
  simp [Slot]

theorem ticks_lost (V : Type) [Fintype V] (M : Set (Fin n)) :
    removed (fun z => decide (z.1 ∉ M)) (ticks V n) = M.toFinset.card * Fintype.card V := by
  let q : Slot V n → Bool := fun z => !(decide (z.1 ∉ M))
  have he : ((ticks V n).filter q).toFinset = M.toFinset ×ˢ univ := by
    ext x
    simp [q,(tick_surface V n).2]
  unfold removed
  rw [← List.toFinset_card_of_nodup ((tick_surface V n).1.filter q),he,card_product,card_univ]

def inflation (V : Type) [Fintype V] (T p : ℝ) :=
  Real.exp ((Fintype.card V:ℝ)*(1/T)*stepPrice p)

theorem inflation_pos (V : Type) [Fintype V] (T p : ℝ) : 0 < inflation V T p :=
  Real.exp_pos _

theorem inflate (V : Type) [Fintype V] (p : ℝ) (ht : 0 < T) (hn : 0 < n) :
    (1+rowStep T n*stepPrice p)^(ticks V n).length ≤ inflation V T p := by
  have hh : 1 + rowStep T n*stepPrice p ≤ Real.exp (rowStep T n*stepPrice p) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  have hd := step_pos ht hn
  refine (pow_le_pow_left₀ (zero_le_one.trans (step_increment hd.le p)) hh _).trans_eq ?_
  rw [← Real.exp_nat_mul,inflation,ticks_length,Nat.cast_mul,← step_exact T hn]
  congr 1
  ring

end Chrono

end Reduction

end Kondo
