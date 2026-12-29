module

public import Kondo.GaugeSpace

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}
open GaugeMap Conduct
variable {R : Matrix (MeshBox m n) (MeshBox m n) ℝ}

def radius (x : Cube m) : ℕ := ∑ a, lapDist 0 (x a)

theorem cubeDist_zero (x : Cube m) : cubeDist 0 x = radius x := by
  simp [cubeDist,radius]

theorem lap_decrease (x : Period m) (hx : x ≠ 0) :
    ∃ b : Bool, lapDist 0 (x + if b then 1 else -1) + 1 = lapDist 0 x := by
  have : Fact (1 < 4*m+6) := ⟨by omega⟩
  have h₁ : (1 : Period m).val = 1 := ZMod.val_one _
  have h₂ := x.val_lt
  have h₃ : x.val ≠ 0 := fun e => hx (ZMod.val_injective _ (e.trans ZMod.val_zero.symm))
  by_cases h : x.val ≤ 2*m+3
  · refine ⟨false,?_⟩
    simp only [lapDist,ZMod.val_zero,Bool.false_eq_true,↓reduceIte,← sub_eq_add_neg,
      ZMod.val_sub (by omega : (1:Period m).val ≤ x.val),h₁]
    unfold Mesh.arc
    omega
  refine ⟨true,?_⟩
  simp only [lapDist,ZMod.val_zero,↓reduceIte,ZMod.val_add,h₁]
  unfold Mesh.arc
  by_cases hy : x.val+1=4*m+6
  · rw [hy,Nat.mod_self]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem radius_decrease (x : Cube m) (hx : x ≠ 0) :
    ∃ y d, step y d = x ∧ radius y + 1 = radius x := by
  obtain ⟨a,ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra! he
    exact hx (funext he)
  obtain ⟨b,hb⟩ := lap_decrease (x a) ha
  refine ⟨step x (a,b),reverseDir (a,b),back _ _,?_⟩
  rw [radius,radius,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ (fun i => lapDist 0 (x i))
    (mem_univ a),add_right_comm]
  congr 1
  · simpa [step,delta] using hb
  apply sum_congr rfl
  intro k hk
  simp [step,delta,(mem_erase.mp hk).1]

end Reduction

end Kondo
