module

public import Kondo.PinchFlux
public import Kondo.BellBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pinch

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P : Op V} {g u T a b t : ℝ} {ω : Probe V}

def gate (V : Type) [Fintype V] : Op V :=
  diagonal fun y => if 0 ≤ net y then 1 else 0

theorem closed (V : Type) [Fintype V] : Cap (gate V) 1 := by
  refine ⟨zero_le_one,fun y => ?_⟩
  rw [one_mul]
  apply Flow.contract
  intro i
  rw [gate,mulVec_diagonal]
  split <;> simp

theorem integer_gap (x : Config V) (hx : 0 < net x) : 1 ≤ net x := by
  obtain ⟨⟨s,p,q⟩,rfl⟩ := (Fold.arrange V).surjective x
  change 0 < net (Fold.unpack s p q) at hx
  change 1 ≤ net (Fold.unpack s p q)
  rw [Bell.collect,sub_pos,Nat.cast_lt] at hx
  rw [Bell.collect,le_sub_iff_add_le]
  exact_mod_cast show 1 + Fold.count q ≤ Fold.count p by omega

theorem cut (o : V → ℕ) (i : V × Bool) :
    comm (leg o i) (gate V) = leg o i * selectQ V true := by
  ext x y
  rw [comm,Matrix.sub_apply,gate,selectQ,ite_eq_left rfl,chargeZero,mul_diagonal,
    diagonal_mul,mul_diagonal]
  by_cases he : leg o i x y = 0
  · simp [he]
  have hc : comm (totalQ V) (leg o i) = -leg o i := charge_car o i.1 i.2
  rw [comm,charge_diagonal] at hc
  have hm := congrArg (fun Z : Op V => Z x y) hc
  simp only [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.neg_apply] at hm
  have hn : net x = net y - 1 := by
    apply mul_right_cancel₀ he
    linarith
  rcases lt_trichotomy (net y) 0 with hy | hy | hy
  · rw [ite_eq_right (not_le.mpr hy),ite_eq_right (by linarith : ¬0 ≤ net x),
      ite_eq_right hy.ne]
    simp
  · rw [hy,hn,hy]
    norm_num
  have h1 := integer_gap y hy
  rw [ite_eq_left hy.le,ite_eq_left (by linarith : 0 ≤ net x),ite_eq_right hy.ne']
  simp

theorem gate_comm (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    Commute (gate V) (H o J g u) := by
  show _ * _ = _ * _
  ext x y
  rw [gate,diagonal_mul,mul_diagonal]
  by_cases he : net x = net y
  · rw [he,mul_comm]
  simp [net_off (charge_H _ _ _ _) x y he]

end Pinch

end Kondo
