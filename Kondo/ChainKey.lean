module

public import Kondo.RateMove

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M L D : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b c h p q r s t u v : ℝ} {m : List M} {i j : I}
  {C U H : I → I → ℝ} {J V P Q R N : I → Poly I M} {G : Input I M}
  {dt : ℝ} {X Y : Poly I M} {k : Key I M}

theorem evalF_delta (x : D →₀ ℝ) (k : D) :
    evalF x (fun j => if j = k then 1 else 0) = x k := by
  rw [evalF,Finsupp.sum,sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  intro hk
  simp [Finsupp.notMem_support_iff.mp hk]

theorem evalF_ext {x y : D →₀ ℝ} (h : ∀ f, evalF x f = evalF y f) : x = y := by
  ext i
  rw [← evalF_delta x,← evalF_delta y,h]

theorem evalF_fuse (z : D →₀ ℝ) (x y : D → ℝ) :
    evalF z (fun i => x i+y i) = evalF z x + evalF z y := by
  simp only [evalF,Finsupp.sum,mul_add,sum_add_distrib]

theorem evalF_factor (z : D →₀ ℝ) (a : ℝ) (x : D → ℝ) :
    evalF z (fun i => a*x i) = a*evalF z x := by
  simp only [evalF,Finsupp.sum,mul_sum,mul_left_comm a]

theorem evalF_diff (z : D →₀ ℝ) (x y : D → ℝ) :
    evalF z (fun i => x i-y i) = evalF z x - evalF z y := by
  simp only [evalF,Finsupp.sum,mul_sub,sum_sub_distrib]

theorem evalF_same {z : D →₀ ℝ} {x y : D → ℝ}
    (h : ∀ i ∈ z.support, x i = y i) : evalF z x = evalF z y :=
  Finsupp.sum_congr (fun i hi => congrArg (z i * ·) (h i hi))

theorem budgetF_of_zero {z : D →₀ ℝ} {w : D → ℝ} (hw : ∀ i, 0 < w i)
    (h : budgetF z w ≤ 0) : z = 0 := by
  by_contra hn
  have ht := Finsupp.support_nonempty_iff.mpr hn
  have hp : 0 < budgetF z w :=
    sum_pos (fun i hi => mul_pos (abs_pos.mpr (Finsupp.mem_support_iff.mp hi)) (hw i)) ht
  exact h.not_gt hp

abbrev Link (I M : Type) := List M × I
abbrev Wire (I M : Type) := Link I M →₀ ℝ

def extendMark (m : List M) (k : Key I M) : Key I M := (k.1++m,k.2)

def withMark (m : List M) (X : Poly I M) : Poly I M :=
  bindF X fun k => Finsupp.single (extendMark m k) 1

def splice (w : Wire I M) (P : I → Poly I M) : Poly I M :=
  bindF w fun k => withMark k.1 (P k.2)

def letter (i : I) : Poly I M := Finsupp.single ([],[i]) 1
def embedWire (w : Wire I M) := splice w letter

theorem splice_eval (w : Wire I M) (P : I → Poly I M) (l : Key I M → ℝ) :
    evalF (splice w P) l =
      evalF w (fun k => evalF (P k.2) (fun u => l (extendMark k.1 u))) := by
  simp only [splice,withMark,evalF_bind,evalF_single,one_mul]

theorem embed_eval (w : Wire I M) (l : Key I M → ℝ) :
    evalF (embedWire w) l = evalF w (fun k => l (k.1,[k.2])) := by
  simp only [embedWire,splice_eval,letter,evalF_single,one_mul,extendMark,List.nil_append]

end Reduction

end Kondo
