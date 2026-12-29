module

public import Kondo.ArrivalRemove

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

variable [Fintype V]

theorem SpinResponse.improve (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (h : Majorant A σ (highPrice s) e M) (hm : 0 ≤ M)
    (hw : (-1:ℝ)^W.length = e) (y : Bool) (hf : Gas.Good σ S f) (hi : i ∈ S) :
    |A y f W| ≤ M*(highPrice s)^W.length * vol S / 2 := by
  have hu := H.remove (y:=y) k h hm hw zero_le_one (fun _ => le_rfl)
    (plain_travels σ) hf hi (fun _ => True) trivial (fun _ _ _ => trivial)
    (fun _ hx _ hg _ _ => ⟨hg.add_mem (hx.symm ▸ hi) _,rfl⟩)
    (fun hh => by rw [hh.2,mul_one]; exact h y hh.1 hw)
    (by rw [mul_one];exact h y (hf.resetSite i) hw) (k.plain i)
  rwa [mul_one] at hu

theorem SpinResponse.plain (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (h₀ : AtBlank A σ (highPrice s) e)
    (n : ℕ) (h : Majorant A σ (highPrice s) e (n+1)) : Majorant A σ (highPrice s) e 1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    intro y S f W hf hw
    have hr : 0 < highPrice s := mul_pos (by norm_num) (amp_pos k.scale)
    by_cases hs : S = ∅
    · subst S
      simp only [vol,card_empty,pow_zero,mul_one]
      exact (h₀ y hf hw).trans (le_mul_of_one_le_left (by positivity) (by simp))
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
    refine (H.improve k h (by positivity) hw y hf hi).trans ?_
    rw [show ∀ (a c d : ℝ), a*c*d/2 = a/2*c*d by intros;ring]
    have hv := vol_pos S
    gcongr
    push_cast
    linarith

end Reduction

end Kondo
