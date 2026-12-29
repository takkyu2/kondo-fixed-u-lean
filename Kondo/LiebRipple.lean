module

public import Kondo.LiebProbe

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Lieb

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y : Op V} {g u T a b t p q d : ℝ}

abbrev Family (V : Type) [Fintype V] := V × Bool → Probe V

def leg (o : V → ℕ) (i : V × Bool) := c o i.1 i.2

theorem delta (ho : Function.Injective o) (i j : V × Bool) :
    leg o i * (leg o j)ᵀ + (leg o j)ᵀ * leg o i = if i = j then 1 else 0 := by
  simp only [leg,car_mixed o ho,Prod.ext_iff]

theorem unit_leg (ho : Function.Injective o) (i : V × Bool) : Cap (leg o i) 1 :=
  Cap.car (by simp [delta ho])

def bracket (p : ℝ) (X Y : Op V) := X*Y - p • (Y*X)

def detect (o : V → ℕ) (p : ℝ) (φ : Family V) : Probe V where
  toFun X := ∑ i, φ i (bracket p X (leg o i))
  map_add' X Y := by
    simp only [bracket,Matrix.add_mul,Matrix.mul_add,smul_add,add_sub_add_comm,map_add,
      Finset.sum_add_distrib]
  map_smul' t X := by
    simp only [bracket,smul_mul_assoc,mul_smul_comm,smul_comm p t,← smul_sub,map_smul,
      RingHom.id_apply,Finset.smul_sum]

theorem detect_eq (o : V → ℕ) (p : ℝ) (φ : Family V) (X : Op V) :
    detect o p φ X = ∑ i, φ i (bracket p X (leg o i)) := rfl

def Ripple (o : V → ℕ) (p : ℝ) (X : Op V) (a : ℝ) :=
  ∀ (φ : Family V) (q : ℝ), 0 ≤ q → (∀ i, Test (φ i) q) → |detect o p φ X| ≤ a*q

theorem Ripple.mono (h : Ripple o p X a) (hab : a ≤ b) : Ripple o p X b :=
  fun φ q hq hf => (h φ q hq hf).trans (mul_le_mul_of_nonneg_right hab hq)

theorem Ripple.zero : Ripple o p (0 : Op V) 0 := by
  intro φ q _ _
  simp

theorem Ripple.add (h : Ripple o p X a) (k : Ripple o p Y b) : Ripple o p (X+Y) (a+b) := by
  intro φ q hq hf
  rw [map_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h φ q hq hf) (k φ q hq hf))

theorem Ripple.sub (h : Ripple o p X a) (k : Ripple o p Y b) : Ripple o p (X-Y) (a+b) := by
  intro φ q hq hf
  rw [map_sub,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h φ q hq hf) (k φ q hq hf))

theorem Ripple.scale (h : Ripple o p X a) (x : ℝ) : Ripple o p (x • X) (|x| * a) := by
  intro φ q hq hf
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h φ q hq hf) (abs_nonneg x)

theorem Ripple.sum {I : Type} (S : Finset I) {F : I → Op V} {f : I → ℝ}
    (h : ∀ i ∈ S, Ripple o p (F i) (f i)) : Ripple o p (∑ i ∈ S, F i) (∑ i ∈ S, f i) := by
  intro φ q hq hf
  rw [map_sum,Finset.sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi φ q hq hf)

end Lieb

end Kondo
