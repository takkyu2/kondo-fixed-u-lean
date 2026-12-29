module

public import Kondo.ChainExact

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
variable {W Z : I → Wire I M} {w : Wire I M}
variable [Fintype I] [Fintype M]

def grade (e : ℕ → Prop) (P : I → Poly I M) (i : I) :=
  (P i).filter (fun k => e k.2.length)

omit [Fintype M] in
theorem grade_wind (e : ℕ → Prop) (W : I → Wire I M) (H : I → I → ℝ)
    (P : I → Poly I M) :
    grade e (wind W H P) = wind W H (grade e P) := by
  funext i
  apply evalF_ext
  intro l
  rw [grade,evalF_filter,wind_eval,wind_eval]
  simp only [grade,evalF_filter,extendMark]
  rfl

omit [Fintype I] [Fintype M] in
theorem grade_add (e : ℕ → Prop) (P Q : I → Poly I M) :
    grade e (P+Q) = grade e P + grade e Q := by
  funext i
  exact Finsupp.filter_add

omit [Fintype I] [Fintype M] in
theorem grade_letter (e : ℕ → Prop) :
    grade e (letter (I:=I) (M:=M)) = if e 1 then letter else 0 := by
  funext i
  apply evalF_ext
  intro l
  rw [grade,evalF_filter,letter,evalF_single]
  split <;> simp_all [letter,evalF_single]

theorem Driven.grade (h : Driven W H P Q) (e : ℕ → Prop) :
    Driven W H (Reduction.grade e P) (Reduction.grade e Q) := by
  intro i
  rw [← grade_wind]
  conv_lhs => rw [Reduction.grade,h i]
  simp only [Reduction.grade,clip,Finsupp.filter_add]
  ext k
  simp only [Finsupp.add_apply,Finsupp.filter_apply]
  split <;> split <;> simp

theorem Loaded.grade (h : Loaded W dt C U P Q) (e : ℕ → Prop) (he : ¬e 1) :
    Driven W (weighted dt C) (Reduction.grade e P) (Reduction.grade e Q) := by
  have ht := Driven.grade h e
  rw [grade_add,grade_wind,grade_letter,ite_eq_right he,map_zero,add_zero] at ht
  exact ht

theorem Loaded.odd (h : Loaded W dt C U P Q) (ho : ∀ i, InSector 1 (P i))
    (hw : Lines W d q a) (hd : Travel d) (hq : 0 < q) (hs : 0 ≤ s)
    (hh : Rows (weighted dt C) d s) (hc : a*s ≤ 1/2) (i : I) : InSector 1 (Q i) := by
  let e (n : ℕ) := n % 2 = 1
  have hp : Reduction.grade e P = P := by
    funext j
    ext k
    rw [Reduction.grade,Finsupp.filter_apply]
    split
    · rfl
    next he => exact ((ho j).apply k he).symm
  have ht := Driven.grade h e
  rw [grade_add,grade_wind,grade_letter,ite_eq_left (by rfl : e 1),hp] at ht
  have hz := Driven.unique h ht hw hd hq hs hh hc
  intro k hk
  by_contra hn
  have hh : ¬e k.2.length := hn
  apply Finsupp.mem_support_iff.mp hk
  rw [hz,Reduction.grade,Finsupp.filter_apply]
  exact ite_eq_right hh

end Reduction

end Kondo
